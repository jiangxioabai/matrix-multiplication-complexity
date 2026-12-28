import MatrixComplexityLean.HigherGrouping

/-! # Binary executions with three unique variable sockets and arbitrary fixed tensors -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule

variable {r w : ℕ} {S T : Set Socket}
abbrev NetworkFn (n d : ℕ) (I : Type) := Data (Tables n d) → Data I

def socketPort (s : Socket) (x : Row n d) : Tables n d := match s with
  | .q => .inl x
  | .k => .inr (.inl x)
  | .r => .inr (.inr x)

def productsAt (u : Fin r → I) (v : Fin r → J) (x : Data I) (y : Data J) : Data (Fin r) :=
  fun k => x (u k) * y (v k)

/-- Binary contractions with at most w joint index assignments at a node.
The two projections may overlap on arbitrary hyperedges. We even allow any
fixed linear recombination of the elementary products for free. -/
inductive Execution (n d w : ℕ) : {I : Type} → Set Socket → NetworkFn n d I → Prop
  | fixed {I : Type} (c : Data I) : Execution n d w ∅ (fun _ => c)
  | read (s : Socket) : Execution n d w {s} (fun x i => x (socketPort s i))
  | merge {I J K : Type} {S T : Set Socket} {f : NetworkFn n d I} {g : NetworkFn n d J}
      {r : ℕ} (u : Fin r → I) (v : Fin r → J) (A : Data (Fin r) →ₗ[ℝ] Data K) :
      Execution n d w S f → Execution n d w T g → Disjoint S T → r ≤ w →
      Execution n d w (S ∪ T) (fun x => A (productsAt u v (f x) (g x)))

variable {f : NetworkFn n d I} {g : NetworkFn n d J}

theorem Execution.depends (h : Execution n d w S f) {x y : Sample n d}
    (he : EqOn x y S) : f (basisInputs x) = f (basisInputs y) := by
  induction h with
  | fixed => rfl
  | read s =>
    have hh := he (mem_singleton s)
    cases s <;> simp [socketPort,basisInputs,hh]
  | merge _ _ _ _ _ _ _ ih ig =>
    dsimp only
    rw [ih (he.mono subset_union_left),ig (he.mono subset_union_right)]

def freeze (u : Fin r → I) (v : Fin r → J) (y : Data J) : Data I →ₗ[ℝ] Data (Fin r) where
  toFun x := productsAt u v x y
  map_add' x z := by funext i; simp [productsAt,add_mul]
  map_smul' c x := by funext i; simp [productsAt,mul_assoc]

theorem commute_product (u : Fin r → I) (v : Fin r → J) (x : Data I) (y : Data J) :
    productsAt u v x y = productsAt v u y x := by funext; simp [productsAt,mul_comm]

theorem split_sockets (hs : S ∪ T = univ) (hd : Disjoint S T) (h₁ : S ≠ univ) (h₂ : T ≠ univ) :
    (∃ a : Socket, S = {a}) ∨ (∃ a : Socket, T = {a}) := by
  have h (x : Socket) : x ∈ S ∨ x ∈ T := (show x ∈ S ∪ T by rw [hs]; trivial)
  have ha (x : Socket) : x ∈ S → x ∉ T := fun hu => Set.disjoint_left.mp hd hu
  have hb (x : Socket) : x ∈ T → x ∉ S := fun hu => Set.disjoint_right.mp hd hu
  have hall {U : Set Socket} (h : U ≠ univ) : ¬(Socket.q ∈ U ∧ Socket.k ∈ U ∧ Socket.r ∈ U) := by
    rintro ⟨a,b,c⟩
    exact h (Set.eq_univ_of_forall fun x => by cases x <;> assumption)
  have one {U : Set Socket} {a : Socket} (h : ∀ x, x ∈ U ↔ x = a) : ∃ s, U = {s} :=
    ⟨a,Set.ext h⟩
  have hx := hall h₁
  have hy := hall h₂
  rcases h .q with q|q <;> rcases h .k with k|k <;> rcases h .r with r|r
  · exact (hx ⟨q,k,r⟩).elim
  · right; apply one (a:=.r); intro x; cases x <;> simp [r,ha _ q,ha _ k]
  · right; apply one (a:=.k); intro x; cases x <;> simp [k,ha _ q,ha _ r]
  · left; apply one (a:=.q); intro x; cases x <;> simp [q,hb _ k,hb _ r]
  · right; apply one (a:=.q); intro x; cases x <;> simp [q,ha _ k,ha _ r]
  · left; apply one (a:=.k); intro x; cases x <;> simp [k,hb _ q,hb _ r]
  · left; apply one (a:=.r); intro x; cases x <;> simp [r,hb _ q,hb _ k]
  · exact (hy ⟨q,k,r⟩).elim

end MatrixComplexity.TensorAttention
