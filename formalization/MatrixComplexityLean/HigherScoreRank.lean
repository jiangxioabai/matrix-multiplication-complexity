import MatrixComplexityLean.HigherWeighted
import MatrixComplexityLean.HigherLocalRank

/-! # The score-product rank bound with unrestricted width -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule

def aLeft (x : Data (Input (m+1) d)) : Mat (m+1) d :=
  Matrix.of fun i u => Q x i u + K₂ x 0 u

def aRight (x : Data (Input (m+1) d)) : Mat d m :=
  Matrix.of fun u j => K₁ x j.succ u - K₁ x 0 u

def aDir (i : Row (m+1) d) : Data (Input (m+1) d) :=
  assign (Matrix.single i.1 i.2 1) 0 0 0 0

def bDir (j : Row d m) : Data (Input (m+1) d) :=
  assign 0 (Matrix.of (Fin.cons 0 fun k u => Matrix.single j.1 j.2 (1:ℝ) u k)) 0 0 0

theorem two_slices (x : Data (Input (m+1) d)) (i : Row (m+1) d) (j : Row d m) (u v : ℝ) :
    aLeft (slice x (aDir i) (bDir j) u v) = aLeft x + u • Matrix.single i.1 i.2 (1:ℝ) ∧
    aRight (slice x (aDir i) (bDir j) u v) = aRight x + v • Matrix.single j.1 j.2 (1:ℝ) := by
  constructor <;> ext <;>
    simp [aLeft,aRight,slice,aDir,bDir,assign,Q,K₁,K₂,Matrix.single_apply] <;> split_ifs <;> ring

theorem ga_slice (x : Data (Input (m+1) d)) (i : Row (m+1) d) (j : Row d m) (o : Side m) :
    ∃ (g : ℝ → ℝ) (a : ℝ), ∀ u v, ga o (slice x (aDir i) (bDir j) u v) =
        g v + u * (a + v * rectangularCoefficients i j o) := by
  let A := Matrix.single i.1 i.2 (1:ℝ)
  let B := Matrix.single j.1 j.2 (1:ℝ)
  refine ⟨fun v => (aLeft x * (aRight x + v • B)) o.1 o.2,(A*aRight x) o.1 o.2,?_⟩
  intro u v
  let y := slice x (aDir i) (bDir j) u v
  change (aLeft y * aRight y) o.1 o.2 = _
  obtain ⟨hl,hr⟩ := two_slices x i j u v
  rw [hl,hr,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add A,Matrix.mul_smul,← matrix_unit_product i j o]
  rfl

theorem theorem_3_2 [NeZero d] {U : Set (Data (Input n d))}
    (hn : 2 ≤ n) (ho : IsOpen U) (hu : U.Nonempty)
    (he : EAC U (attention .strassen) s) :
    rectRank n d (n-1) ≤ 2*s := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨V,hv,hvo,hc,z,hz⟩ := subdomain ho hu
    obtain ⟨C,hs,_,he⟩ := he
    obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt C.program z (he _ (hv hz)).1
    have hr : ∀ x ∈ V, P.toProgram.StandardRegularAt x :=
      fun x hx => by rw [hP]; exact (he _ (hv hx)).1
    have hp (x) (hx : x ∈ V) (i) : P.toProgram.eval x (C.port i) = attention .strassen x i := by
      rw [hP]; exact congrFun (he _ (hv hx)).2 i
    have h (o : Side m) : shift V z (ga o) ∈ traceSpace V z P := by
      rw [← delta_a]
      exact difference_mem hvo hc hz P hr _ hp _ _ _
    have ht := trace_mixed P (hr _ hz) (hvo.mem_nhds hz) ga h aDir bDir
      (fun e => rectangularCoefficients e.1 e.2.1 e.2.2) (ga_slice z)
    rw [hP] at ht
    exact (rank_cost ht).trans (Nat.mul_le_mul_left _ ((nonlinear_le _).trans hs))

end MatrixComplexity.TensorAttention
