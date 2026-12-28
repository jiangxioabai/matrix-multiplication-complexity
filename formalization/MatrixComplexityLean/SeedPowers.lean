import MatrixComplexityLean.SeedForms

/-! # Tensor products of coordinate subproblems -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]

def weave : (P×Q) × (I×J) ↪ (P×I) × (Q×J) :=
  ⟨fun e => ((e.1.1,e.2.1),(e.1.2,e.2.2)),by intro a b hab; simp only [Prod.mk.injEq] at hab; grind⟩

omit [Fintype P] [Fintype Q] in
theorem weave_at (e : (P×Q) × (I×J)) :
    weave e = ((e.1.1,e.2.1),(e.1.2,e.2.2)) := rfl

def weaveE (E : Finset (P×Q)) (H : Finset (I×J)) := (E ×ˢ H).map weave

theorem Board.tensor [Fintype I] [Fintype J] [Fintype L]
    {E : Finset (P×Q)} {H : Finset (I×J)} (ht : Board F D E r) (hu : Board F L H s) :
    Board F (D×L) (weaveE E H) (r*s) := by
  have he (e : weaveE E H) :
      (e.val.1.1,e.val.2.1) ∈ E ∧ (e.val.1.2,e.val.2.2) ∈ H := by
    obtain ⟨⟨i,j⟩,hi⟩ := e
    obtain ⟨⟨a,b⟩,ha,hb⟩ := Finset.mem_map.mp hi
    have := Finset.mem_product.mp ha
    rw [weave_at,Prod.mk.injEq] at hb
    rcases hb with ⟨rfl,rfl⟩
    exact this
  let out : weaveE E H → E × H := fun e =>
    (⟨_,(he e).1⟩,⟨_,(he e).2⟩)
  apply board_of_grid
  have h := (ht.grid.boxed hu.grid).pull
    (weave (P:=P) (Q:=I) (I:=D) (J:=L)) (weave (P:=D) (Q:=L) (I:=Q) (J:=J)) out
  convert h using 1
  funext a b e
  simp only [box,Grid,weave_at,out,Prod.ext_iff,ite_mul,one_mul,zero_mul]
  split_ifs <;> first | rfl | grind

theorem Board.powers {E : Finset (P×Q)} (ht : Board F D E r) (hk : 0 < k) :
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (H : Finset (X×Z)),
      Fintype.card X = Fintype.card P ^ k ∧ Fintype.card Y = Fintype.card D ^ k ∧
      Fintype.card Z = Fintype.card Q ^ k ∧ H.card = E.card ^ k ∧ Board F Y H (r^k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨P,D,Q,‹_›,‹_›,‹_›,E,by simp [ht]⟩
  | succ l _ ih =>
    obtain ⟨X,Y,Z,hx,hy,hz,H,hp,hd,hq,he,h⟩ := ih
    letI := hx
    letI := hy
    letI := hz
    refine ⟨X×P,Y×D,Z×Q,inferInstance,inferInstance,inferInstance,weaveE H E,?_⟩
    simp only [Fintype.card_prod,hp,hd,hq,pow_succ,weaveE,Finset.card_map,Finset.card_product,he]
    exact ⟨trivial,trivial,trivial,trivial,h.tensor ht⟩

end MatrixComplexity.LimitedRandomness
