import MatrixComplexityLean.VerificationTameBands
import MatrixComplexityLean.VerificationSignedRectangle

/-!
# Stabilization of the signed mixed derivative errors

After the other inputs are fixed, a slice involves just two varying
coordinates and the tilt scale. Take both derivatives in this finite
coordinate chart before restricting it to the one-dimensional fiber.
-/

noncomputable section
namespace MatrixComplexity.MatrixProductVerification
open FirstOrder Set Filter AnalyticRank
open scoped Topology

variable {L : Language} [L.Structure ℝ]

theorem ExpField.finsum (F : ExpField L) {α ι : Type*} (s : Finset ι)
    {f : ι → (α → ℝ) → ℝ} (h : ∀ i, DefinableFun L univ (f i)) :
    DefinableFun L univ (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using L.definableFun_const α F.ops.zero_mem
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact definable_binary_comp F.ops.add (h i) ih

variable {I J D E : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype E]
  [DecidableEq I] [DecidableEq J]

private theorem def_update {α : Type} [DecidableEq α] (L : Language) [L.Structure ℝ]
    (x : α → ℝ) (i a : α) (u : Fin 3) :
    DefinableFun L univ (fun q : Fin 3 → ℝ => Function.update x i (q u) a) := by
  by_cases h : a = i
  · simp only [h,Function.update_self]
    exact DefinableFun.proj L
  · simp only [Function.update_of_ne h]
    exact L.definableFun_const _ (mem_univ _)

theorem ExpField.stable_gap (F : ExpField L) (o : OMinimal L)
    {g : (BlockVars I J D → ℝ) → E → ℝ} (hg : DefinableMap L univ g)
    (target : I × (J × E) → ℝ) (x : I → ℝ) (y : J → ℝ) (v : D → ℝ)
    (e : I × (J × E)) (s : Bool) (ε : ℝ) :
    let err := fun a b w t k => g (pack (a,b,w) t) k - bilinearValue target a b k
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ε ≤ signedGapSign s * mixedError err x y v t e) ∨
      ∀ᶠ t in 𝓝[>] (0 : ℝ), signedGapSign s * mixedError err x y v t e < ε := by
  intro err
  let X (q : Fin 3 → ℝ) := Function.update x e.1 (q 0)
  let Y (q : Fin 3 → ℝ) := Function.update y e.2.1 (q 1)
  let slice (q : Fin 3 → ℝ) := err (X q) (Y q) v (q 2) e.2.2
  have hp : DefinableMap L univ (fun q : Fin 3 → ℝ => pack (X q,Y q,v) (q 2)) := by
    rintro ((i|j)|(k|u))
    · exact def_update L x _ i 0
    · exact def_update L y _ j 1
    · exact L.definableFun_const _ (mem_univ (v k))
    · exact DefinableFun.proj L (i := (2:Fin 3))
  have hb : DefinableFun L univ (fun q => bilinearValue target (X q) (Y q) e.2.2) := by
    unfold bilinearValue
    refine F.finsum _ (fun i => F.finsum _ (fun j => ?_))
    exact definable_binary_comp F.ops.mul
      (definable_binary_comp F.ops.mul (L.definableFun_const _ (mem_univ _))
        (def_update L x _ i 0)) (def_update L y _ j 1)
  have hslice : DefinableFun L univ slice :=
    definable_binary_comp (f := (· - ·)) F.ops.sub ((hg e.2.2).comp hp) hb
  have hd := definable_coordinateDeriv F.ops F.lt
    (definable_coordinateDeriv F.ops F.lt hslice 0) 1
  have hline : DefinableMap L univ (fun t : Unit → ℝ => ![x e.1,y e.2.1,t ()]) := by
    intro i
    fin_cases i
    · exact L.definableFun_const _ (mem_univ (x e.1))
    · exact L.definableFun_const _ (mem_univ (y e.2.1))
    · exact DefinableFun.proj L (i := ())
  have hmix : DefinableFun L univ (fun t : Unit → ℝ => mixedError err x y v (t ()) e) := by
    simpa [Function.comp_def,slice,X,Y,mixedError,coordinateSlice,
      Function.update_apply] using hd.comp hline
  let S : Set ℝ := {t | signedGapSign s * mixedError err x y v t e < ε}
  have hs : Definable univ L {q : Unit → ℝ | q () ∈ S} :=
    F.compare (definable_binary_comp F.ops.mul
      (L.definableFun_const _ (mem_univ (signedGapSign s))) hmix)
      (L.definableFun_const _ (mem_univ ε))
  rcases o.stabilizes S hs with h | h
  · exact Or.inr h
  · exact Or.inl (h.mono fun _ h' => le_of_not_gt h')

end MatrixComplexity.MatrixProductVerification
