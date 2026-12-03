param(
  [Parameter(Mandatory = $true)]
  [string]$UpstreamCheckout
)

$ErrorActionPreference = 'Stop'
if (!$env:LEAN_PATH) {
  throw 'Run this script with lake env from the local formalization directory.'
}

$localProject = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$upstream = (Resolve-Path -LiteralPath $UpstreamCheckout).Path
$upstreamLean = Join-Path $upstream 'lean'
$expectedRevision = '3344da59991ed94f9ba711217b29c1d760badfa6'
$expectedMathlib = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
$revision = & git -C $upstream rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $revision -ne $expectedRevision) {
  throw "Expected OpenAI Math revision $expectedRevision, found $revision"
}
& git -C $upstream diff --quiet $expectedRevision -- 'lean/OAI'
if ($LASTEXITCODE -ne 0) {
  throw 'The tracked upstream Lean sources differ from the pinned revision.'
}
$manifest = Get-Content -Raw -LiteralPath (Join-Path $localProject 'lake-manifest.json') | ConvertFrom-Json
$mathlib = $manifest.packages | Where-Object { $_.name -eq 'mathlib' }
if ($mathlib.rev -ne $expectedMathlib) {
  throw "The local project must use Mathlib revision $expectedMathlib."
}

$localOleans = Join-Path $localProject '.lake/build/lib/lean'
$required = @('AlgebraicBorderRank', 'CoefficientRankIndex')
foreach ($module in $required) {
  if (!(Test-Path -LiteralPath (Join-Path $localOleans "MatrixComplexityLean/$module.olean"))) {
    throw "Build MatrixComplexityLean.$module in the local project first."
  }
}

$outputDirectory = Join-Path $localProject ".lake/upstream-border/$expectedRevision"
$pathSeparator = [IO.Path]::PathSeparator
$env:LEAN_PATH = $outputDirectory + $pathSeparator + $localOleans + $pathSeparator + $env:LEAN_PATH
$seen = [System.Collections.Generic.HashSet[string]]::new()

function Build-UpstreamModule([string]$Module) {
  if (!$seen.Add($Module)) { return }
  $relative = $Module.Replace('.', '/')
  $source = Join-Path $upstreamLean "$relative.lean"
  $output = Join-Path $outputDirectory "$relative.olean"
  foreach ($line in Get-Content -LiteralPath $source) {
    if ($line -match '^(?:public\s+)?import\s+(OAI\.[A-Za-z0-9.]+)\s*$') {
      Build-UpstreamModule $Matches[1]
    }
  }
  if (Test-Path -LiteralPath $output) { return }
  New-Item -ItemType Directory -Path (Split-Path -Parent $output) -Force | Out-Null
  Write-Output "Building $Module"
  $temporary = "$output.$PID.tmp.olean"
  try {
    & lean -j 1 -DautoImplicit=false "--root=$upstreamLean" -o $temporary $source
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $Module" }
    Move-Item -LiteralPath $temporary -Destination $output -Force
  }
  finally {
    if (Test-Path -LiteralPath $temporary) {
      Remove-Item -LiteralPath $temporary
    }
  }
}

Push-Location -LiteralPath $localProject
try {
  Build-UpstreamModule 'OAI.LinearAlgebra.SpectralBooks.BorderRank'
  Write-Output 'Checking the real coefficient to geometric border rank bridge'
  & lean -j 1 "--root=$PSScriptRoot" (Join-Path $PSScriptRoot 'RealBorderBridge.lean')
  if ($LASTEXITCODE -ne 0) { throw 'Lean failed on RealBorderBridge.lean' }
}
finally {
  Pop-Location
}
