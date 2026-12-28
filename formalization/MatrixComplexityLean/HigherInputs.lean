import MatrixComplexityLean.StrassenAttentionTrace
import MatrixComplexityLean.ExponentialReadout
import MatrixComplexityLean.CircuitRationalOutputs

/-! # The two normalized triple-score mechanisms and independent input ports -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


abbrev Mat (n d : ℕ) := Matrix (Fin n) (Fin d) ℝ
abbrev Row (n d : ℕ) := Fin n × Fin d
abbrev Pair (n : ℕ) := Row n n
abbrev Triple (n : ℕ) := Fin n × Pair n
abbrev Tables (n d : ℕ) := Row n d ⊕ Row n d ⊕ Row n d
abbrev Input (n d : ℕ) := Tables n d ⊕ Fin n ⊕ Fin n

inductive Kind | strassen | tensor

def Q (x : Data (Input n d)) : Mat n d := Matrix.of fun i u => x (.inl (.inl (i,u)))
def K₁ (x : Data (Input n d)) : Mat n d := Matrix.of fun j u => x (.inl (.inr (.inl (j,u))))
def K₂ (x : Data (Input n d)) : Mat n d := Matrix.of fun k u => x (.inl (.inr (.inr (k,u))))
def values (x : Data (Input n d)) : Data (Fin n) := fun j => x (.inr (.inl j))
def weights (x : Data (Input n d)) : Data (Fin n) := fun k => x (.inr (.inr k))

def assign (q u r : Mat n d) (v w : Data (Fin n)) : Data (Input n d) :=
  Sum.elim (Sum.elim (fun e => q e.1 e.2) (Sum.elim (fun e => u e.1 e.2) (fun e => r e.1 e.2)))
    (Sum.elim v w)

def scores (mode : Kind) (x : Data (Input n d)) :=
  match mode with
  | .strassen => strassenScore (Q x) (K₁ x) (K₂ x)
  | .tensor => tensorScore (Q x) (K₁ x) (K₂ x)

def attention (mode : Kind) (x : Data (Input n d)) :=
  normalizedPairAttention (scores mode x) (values x) (weights x)

def scoreAt (mode : Kind) (i : Fin n) (p : Pair n) : Scalar (Input n d) :=
  fun x => scores mode x i p.1 p.2

def vw (p : Pair n) : Scalar (Input n d) := fun x => values x p.1 * weights x p.2

def den (mode : Kind) (i : Fin n) : Scalar (Input n d) :=
  fun x => ∑ p : Pair n, Real.exp (scoreAt mode i p x)

def num (mode : Kind) (i : Fin n) : Scalar (Input n d) :=
  fun x => ∑ p : Pair n, vw p x * Real.exp (scoreAt mode i p x)

def size (mode : Kind) (n d : ℕ) := sInf {s | EAC univ (attention (n:=n) (d:=d) mode) s}
def transSize (mode : Kind) (n d : ℕ) := sInf {a | TC univ (attention (n:=n) (d:=d) mode) a}

variable {U : Set (Data (Input n d))} {x₀ : Data (Input n d)}
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar (Input n d) →ₗ[ℚ] ℝ}
  {mode : Kind}

theorem ratio (mode : Kind) (x : Data (Input n d)) (i : Fin n) :
    attention mode x i = num mode i x / den mode i x := by
  rw [attention,normalizedPairAttention_eq_ratio,num,den,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    dsimp only [vw,scoreAt]; ring

theorem den_pos [NeZero n] (mode : Kind) (i : Fin n) (x : Data (Input n d)) :
    0 < den mode i x := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem stationary_score (mode : Kind) (i : Fin n) (p : Pair n)
    (h : ∀ j, Fixed A D (fun x => x j)) : Fixed A D (scoreAt mode i p) := by
  have hq (u) : Fixed A D (fun x => Q x i u) := h _
  have hu (u) : Fixed A D (fun x => K₁ x p.1 u) := h _
  have hr (u) : Fixed A D (fun x => K₂ x p.2 u) := h _
  cases mode with
  | strassen =>
    exact ((Fixed.total fun u => (hq u).mul (hu u)).add
      (Fixed.total fun u => (hu u).mul (hr u))).add (Fixed.total fun u => (hr u).mul (hq u))
  | tensor => exact Fixed.total fun u => ((hq u).mul (hu u)).mul (hr u)

theorem score_on (mode : Kind) (i : Fin n) (p : Pair n) :
    On U (scoreAt mode i p) := by
  have hq (u) : On U (fun x => Q x i u) := on_input _
  have hu (u) : On U (fun x => K₁ x p.1 u) := on_input _
  have hr (u) : On U (fun x => K₂ x p.2 u) := on_input _
  intro x hx
  cases mode with
  | strassen =>
    exact ((Finset.analyticAt_fun_sum Finset.univ (fun u _ => (hq u x hx).fun_mul (hu u x hx))).fun_add
      (Finset.analyticAt_fun_sum Finset.univ (fun u _ => (hu u x hx).fun_mul (hr u x hx)))).fun_add
      (Finset.analyticAt_fun_sum Finset.univ (fun u _ => (hr u x hx).fun_mul (hq u x hx)))
  | tensor =>
    exact Finset.analyticAt_fun_sum Finset.univ fun u _ =>
      ((hq u x hx).fun_mul (hu u x hx)).fun_mul (hr u x hx)

theorem val_on (p : Pair n) : On U (vw p) :=
  (on_input (.inr (.inl p.1) : Input n d)).mul (on_input (.inr (.inr p.2) : Input n d))

theorem den_on (mode : Kind) (i : Fin n) : On U (den mode i) :=
  fun x hx => Finset.analyticAt_fun_sum Finset.univ fun p _ => on_exp (score_on mode i p) x hx

theorem attention_on [NeZero n] (mode : Kind) (i : Fin n) :
    On U (fun x => attention mode x i) := by
  have h : On U (num mode i) := fun x hx =>
    Finset.analyticAt_fun_sum Finset.univ fun p _ => (val_on p x hx).fun_mul (on_exp (score_on mode i p) x hx)
  simp_rw [ratio]
  exact h.div (den_on _ _) (fun x _ => (den_pos _ _ x).ne')

end MatrixComplexity.TensorAttention
