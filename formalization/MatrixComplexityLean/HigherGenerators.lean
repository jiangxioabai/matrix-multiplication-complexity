import MatrixComplexityLean.HigherIndependence

/-! # The three families of Strassen generators -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

abbrev Side (m : ℕ) := Row (m+1) m
abbrev Gens (m : ℕ) := Side m ⊕ Pair m ⊕ Side m

def ga (p : Side m) (x : Data (Input (m+1) d)) :=
  strassenA (Q x) (K₁ x) (K₂ x) p.1 p.2.succ
def gb (p : Pair m) (x : Data (Input (m+1) d)) :=
  strassenB (K₁ x) (K₂ x) p.1.succ p.2.succ
def gc (p : Side m) (x : Data (Input (m+1) d)) :=
  strassenC (Q x) (K₁ x) (K₂ x) p.2.succ p.1

def gen : Gens m → Scalar (Input (m+1) d) := Sum.elim ga (Sum.elim gb gc)

def sparse [NeZero d] : Gens m → Data (Input (m+1) d) :=
  Sum.elim (fun p => assign (pulse d p.1) (pulse d p.2.succ) 0 0 0)
    (Sum.elim (fun p => assign 0 (pulse d p.1.succ) (pulse d p.2.succ) 0 0)
      (fun p => assign (pulse d p.1) 0 (pulse d p.2.succ) 0 0))

variable {U : Set (Data (Input (m+1) d))} {x₀ : Data (Input (m+1) d)}

theorem delta_a (p : Side m) :
    delta (d:=d) .strassen p.1 (p.2.succ,0) = ga p := by
  funext x
  simpa [strassenB,strassenC,ga] using!
    strassenScore_relative_eq (Q x) (K₁ x) (K₂ x) p.1 p.2.succ 0

theorem delta_c (p : Side m) :
    delta (d:=d) .strassen p.1 (0,p.2.succ) = gc p := by
  funext x
  simpa [strassenB,strassenA,gc] using!
    strassenScore_relative_eq (Q x) (K₁ x) (K₂ x) p.1 0 p.2.succ

theorem delta_b (p : Pair m) :
    gb (d:=d) p = fun x => delta .strassen 0 (p.1.succ,p.2.succ) x -
      ga (0,p.1) x - gc (0,p.2) x := by
  funext x
  have h : delta .strassen 0 (p.1.succ,p.2.succ) x =
      ga (0,p.1) x + gb p x + gc (0,p.2) x :=
    strassenScore_relative_eq _ _ _ _ _ _
  rw [h]; ring

theorem delta_on (mode : Kind) (i : Fin (m+1)) (p : Pair (m+1)) :
    On U (delta mode i p) := (score_on _ _ _).sub (score_on _ _ _)

theorem gen_on (p : Gens m) : On U (gen p) := by
  rcases p with a|b|c
  · simp only [gen,Sum.elim_inl,← delta_a]; exact delta_on _ _ _
  · simp only [gen,Sum.elim_inl,Sum.elim_inr,delta_b,← delta_a,← delta_c]
    exact ((delta_on _ _ _).sub (delta_on _ _ _)).sub (delta_on _ _ _)
  · simp only [gen,Sum.elim_inr,← delta_c]; exact delta_on _ _ _

theorem gen_mem (P : Source (Input (m+1) d) s)
    (hm : ∀ i p, shift U x₀ (delta .strassen i p) ∈ traceSpace U x₀ P)
    (p : Gens m) : shift U x₀ (gen p) ∈ traceSpace U x₀ P := by
  rcases p with a|b|c
  · simp only [gen,Sum.elim_inl,← delta_a]; exact hm _ _
  · simp only [gen,Sum.elim_inl,Sum.elim_inr,delta_b,← delta_a,← delta_c,shift_sub]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hm _ _) (hm _ _)) (hm _ _)
  · simp only [gen,Sum.elim_inr,← delta_c]; exact hm _ _

theorem gen_zero (p : Gens m) : gen (d:=d) p 0 = 0 := by
  rcases p with a|b|c <;>
    simp [gen,ga,gb,gc,Q,K₁,K₂,strassenA,strassenB,strassenC,dotProduct]

set_option maxHeartbeats 800000 in
theorem gen_test [NeZero d] (i j : Gens m) :
    gen j (sparse (d:=d) i) = if j = i then 1 else 0 := by
  have hn (u : Fin m) : (0 : Fin (m+1)) ≠ u.succ := (Fin.succ_ne_zero u).symm
  rcases i with a|b|c <;> rcases j with e|f|g <;>
    simp [gen,ga,gb,gc,Q,K₁,K₂,strassenA,strassenB,strassenC,dotProduct,
      sparse,assign,pulse,hn,Prod.ext_iff,ite_and] <;> split_ifs <;> simp_all

theorem gen_independent [NeZero d] (ho : IsOpen U) (hx : x₀ ∈ U) :
    LinearIndependent ℚ (fun i : Gens m => shift U x₀ (gen i)) :=
  independent_on ho hx gen sparse gen_on gen_zero gen_test

theorem gen_card (m : ℕ) :
    Fintype.card (Gens m) = 3*(m+1)^2+1-4*(m+1) := by
  simp only [Gens,Side,Pair,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  apply (Nat.sub_eq_of_eq_add ?_).symm
  ring

end MatrixComplexity.TensorAttention
