import MatrixComplexityLean.SeedProjection

/-! # Surviving measurements after deletion of rows or columns -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]

theorem sparse_rows (S : Finset (P×D)) (u : ℕ) (F : Type) [RCLike F] :
    ∃ W : D → Fin u → F, ∃ R : Mat F P (Fin u) → Mat F P D,
      (∀ f i, i ∉ S → R f i = 0) ∧
      ∀ f i, u ≤ (row S i).card → ∀ g : Fin u → F,
        ∑ k, R f (i,k) * (∑ t, W k t * g t) = ∑ t, f (i,t) * g t := by
  obtain ⟨W,hW⟩ := decoder F D u
  have he (f : Mat F P (Fin u)) (i : P) :
      ∃ y : D → F, (∀ k, (i,k) ∉ S → y k = 0) ∧
        (u ≤ (row S i).card → ∀ g : Fin u → F,
        ∑ k, y k * (∑ t, W k t * g t) = ∑ t, f (i,t) * g t) := by
    by_cases h : u ≤ (row S i).card
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin u) (β:=row S i)
        (by simpa only [Fintype.card_fin,Fintype.card_coe] using h)
      let E := e.trans (Function.Embedding.subtype _)
      obtain ⟨R,hR⟩ := hW E
      refine ⟨fun k => ∑ j, ∑ t, if E t = k then f (i,j) * R j t else 0,?_,?_⟩
      · intro k hk
        have hn (t : Fin u) : E t ≠ k := by
          rintro rfl
          exact hk (row_iff.mp (e t).property)
        simp [hn]
      · intro _ g
        simp only [Finset.sum_mul,ite_mul,zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        conv_rhs => rw [← hR g j]
        simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]
    · exact ⟨0,by simp,fun h' => (h h').elim⟩
  choose R hR hr using he
  exact ⟨W,fun f ik => R f ik.1 ik.2,fun f i => hR f _ _,hr⟩

variable {S : Finset (P×D)} {T : Finset (D×Q)} {E : Finset (P×Q)}

def survives (S : Finset (P×D)) (E : Finset (P×Q)) (u : ℕ) :=
  E.filter fun e => u ≤ (row S e.1).card

theorem Coord.left (h : Coord F S Finset.univ E r) (u : ℕ) :
    Board F (Fin u) (survives S E u) r := by
  obtain ⟨W,R,hR,hr⟩ := sparse_rows S u F
  let U (g : Mat F (Fin u) Q) : Mat F D Q :=
    fun t => ∑ k, W t.1 k * g (k,t.2)
  let f (i : survives S E u) : E := ⟨_,(Finset.mem_filter.mp i.property).1⟩
  have hb := (h.use R U hR (by simp)).pull id id f
  unfold Board
  convert hb using 1
  funext x y i
  exact (hr x i.val.1 (Finset.mem_filter.mp i.property).2 (fun j => y (j,i.val.2))).symm

def reverse (E : Finset (P×Q)) := E.map (Equiv.prodComm _ _).toEmbedding

omit [Fintype P] [Fintype Q] in
@[simp] theorem mem_reverse {i : Q×P} : i ∈ reverse E ↔ i.swap ∈ E := by
  simp [reverse,Finset.mem_map,Equiv.apply_eq_iff_eq_symm_apply]

theorem Coord.swap (h : Coord F S T E r) : Coord F (reverse T) (reverse S) (reverse E) r := by
  have he {X Y : Type} {U : Finset (X×Y)} (i : reverse U) : i.val.swap ∈ U :=
    mem_reverse.mp i.property
  have hb := (BR.flip h).pull (fun i : reverse T => ⟨_,he i⟩)
    (fun i : reverse S => ⟨_,he i⟩) (fun i : reverse E => ⟨_,he i⟩)
  unfold Coord
  convert hb using 1
  funext i j k
  rw [triple_unit,triple_unit]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [Prod.ext_iff,and_comm,mul_comm]

end MatrixComplexity.LimitedRandomness
