import MatrixComplexityLean.PrecisionGraph

/-! # Sharing the mixed products of the two path families -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

variable [Field K] [CharZero K] {B : Type} {G : Graph I J n}
  {S T : Bank B I J K} {D : B → Derivation ℚ K K} {c : ℕ → K}
  {L : I → Formula} {R : J → Formula}

def RowPaid (S : Bank B I J K) (D : B → Derivation ℚ K K) (c : ℕ → K) (L : I → Formula) :=
  ∀ y : J → K, (fun e => D e.1 ((L e.2.1).ev c) * y e.2.2) ∈ Bank.space S

def ColPaid (S : Bank B I J K) (D : B → Derivation ℚ K K) (c : ℕ → K) (R : J → Formula) :=
  ∀ y : I → K, (fun e => D e.1 ((R e.2.2).ev c) * y e.2.1) ∈ Bank.space S

def derivs (D : B → Derivation ℚ K K) (c : ℕ → K) (f : Grid I J) : Cube B I J K :=
  fun e => D e.1 ((f e.2).ev c)

structure Recorded (S : Bank B I J K) (D : B → Derivation ℚ K K)
    (c : ℕ → K) (G : Graph I J n) : Prop where
  row : ∀ a, RowPaid S D c (G.left a)
  col : ∀ a, ColPaid S D c (G.right a)
  mixed : derivs D c G.out ∈ Bank.space S

theorem Recorded.mono (h : Recorded S D c G) (hs : S ⊆ T) : Recorded T D c G :=
  ⟨fun a y => Bank.mono hs (h.row a y),fun a y => Bank.mono hs (h.col a y),Bank.mono hs h.mixed⟩

def joint (D : B → Derivation ℚ K K) (c : ℕ → K) (k : ℕ)
    (L : I → Formula) (R : J → Formula) : Slot B I J K :=
  (⟨fun i => D i (c k),fun i => (L i).ev c,0⟩,
   ⟨0,fun i => (L i).ev c,fun j => (R j).ev c⟩)

theorem paid_row (h : RowPaid S D c L) (hp : joint D c k L R ∈ S) :
    RowPaid S D c (fun i => .mul (.slot k) (L i)) := by
  intro y
  convert (Bank.space S).add_mem (Bank.ab hp y) ((Bank.space S).smul_mem (c k) (h y)) using 1
  funext e
  simp only [joint,Formula.ev,Derivation.leibniz,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
  ring

theorem paid_col (h : ColPaid S D c R) (hp : joint D c k L R ∈ S) :
    ColPaid S D c (fun j => .mul (.slot k) (R j)) := by
  intro y
  convert (Bank.space S).add_mem (Bank.ac hp y) ((Bank.space S).smul_mem (c k) (h y)) using 1
  funext e
  simp only [joint,Formula.ev,Derivation.leibniz,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
  ring

theorem paid_term (h : RowPaid S D c L) (g : ColPaid S D c R)
    (hp : joint D c k L R ∈ S) (z : ℕ) :
    (fun e => D e.1 (c z * (L e.2.1).ev c * (R e.2.2).ev c)) ∈ Bank.space S := by
  convert (Bank.space S).add_mem (Bank.bc hp (fun i => D i (c z)))
    ((Bank.space S).add_mem (h fun j => c z*(R j).ev c) (g fun i => c z*(L i).ev c)) using 1
  funext e
  simp only [joint,Derivation.leibniz,smul_eq_mul,Pi.add_apply]
  ring

theorem RowPaid.add {M : I → Formula} (h : RowPaid S D c L) (g : RowPaid S D c M) :
    RowPaid S D c (fun i => .add (L i) (M i)) := by
  intro y
  convert (Bank.space S).add_mem (h y) (g y) using 1
  funext e
  simp [Formula.ev,add_mul]

theorem ColPaid.add {M : J → Formula} (h : ColPaid S D c R) (g : ColPaid S D c M) :
    ColPaid S D c (fun i => .add (R i) (M i)) := by
  intro y
  convert (Bank.space S).add_mem (h y) (g y) using 1
  funext e
  simp [Formula.ev,add_mul]

theorem Recorded.step (h : Recorded S D c G) {a b : Fin n}
    (h₁ : joint D c (6*s) (G.left a) (G.right a) ∈ S)
    (h₂ : joint D c (6*s+1) (G.left b) (G.right b) ∈ S)
    (h₃ : joint D c 0 (G.left a) (G.right b) ∈ S)
    (h₄ : joint D c 0 (G.left b) (G.right a) ∈ S) : Recorded S D c (G.step s a b) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => h.row j) i
    exact (paid_row (h.row a) h₁).add (paid_row (h.row b) h₂)
  · intro i
    refine Fin.cases ?_ (fun j => h.col j) i
    exact (paid_col (h.col a) h₁).add (paid_col (h.col b) h₂)
  · convert (Bank.space S).add_mem h.mixed ((Bank.space S).add_mem
      ((Bank.space S).add_mem (paid_term (h.row a) (h.col a) h₁ (6*s+2))
        (paid_term (h.row a) (h.col b) h₃ (6*s+3)))
      ((Bank.space S).add_mem (paid_term (h.row b) (h.col a) h₄ (6*s+4))
        (paid_term (h.row b) (h.col b) h₂ (6*s+5)))) using 1
    funext e
    simp [derivs,Graph.step,Formula.ev,term]

end Hessian

end MatrixComplexity.AttentionPrecision
