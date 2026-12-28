import MatrixComplexityLean.HigherStoredDifferences

/-! # Adding reference cubics, then absorbing the overhead in the local bound -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

variable {U V W : Space X} {f g : Val X} {t : ℕ}

open ExactPolynomialAttention.JetCircuit
variable [NeZero n] {Ω : Set (Data (Input n d))}

def scoreBound (n d s : ℕ) := traceCost n d s+d+n*d

theorem scores_bound (ho : IsOpen Ω) (hu : Ω.Nonempty)
    (h : EAC Ω (attention .tensor) s) : muCP n d ≤ scoreBound n d s := by
  obtain ⟨U,p,hh⟩ := differences ho hu h
  let v (x : Data (Tables n d)) : Data (Input n d) := Sum.elim x 0
  have hv (i : Input n d) : (fun x => v x i) ∈ sources (Tables n d) := by
    cases i with
    | inl i => exact Plan.start.coord _
    | inr i => exact Plan.start.const _
  obtain ⟨W,q,_,ht⟩ := p.replay Plan.start v hv
  let k (i : Fin d) : Val (Tables n d) := fun x => x (.inr (.inl (0,i)))
  let r (i : Fin d) : Val (Tables n d) := fun x => x (.inr (.inr (0,i)))
  obtain ⟨V,hv',hw,hg⟩ := q.products Finset.univ k r (fun i => q.coord _)
    (fun i => q.coord _)
  let y (i : Row n d) : Val (Tables n d) := fun x => x (.inl i)
  obtain ⟨R,hr,hle,hu'⟩ := hv'.products Finset.univ y (fun i => k i.2*r i.2)
    (fun i => hv'.coord _) (fun i => hg _ (Finset.mem_univ _))
  simp only [zero_add,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at hr
  apply Produces.bound
  refine ⟨R,hr,?_⟩
  rintro ⟨i,j,l⟩
  have eq : (fun x : Data (Tables n d) => cp x (i,j,l)) =
      (fun x => delta .tensor i (j,l) (v x)) + ∑ u : Fin d, y (i,u) * (k u * r u) := by
    funext x
    simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,y,k,r,delta,scoreAt,
      scores,tensorScore,Q,K₁,K₂,v,Sum.elim_inl,cp,mul_assoc,Matrix.of_apply,sub_add_cancel]
  rw [eq]
  exact R.add_mem (hle (hw (ht _ (hh i (j,l))))) (R.sum_mem (fun i' _ => hu' (i,i') (Finset.mem_univ _)))

variable [NeZero d]

theorem theorem_5_1 (ho : IsOpen Ω) (hu : Ω.Nonempty)
    (h : EAC Ω (attention .tensor) s) :
    muCP n d ≤ jetCost 3*s+7*n*d ∧ muP n d ≤ jetCost 3*s+7*n*d+n^3 ∧
    (2 ≤ n → d ≤ n → muCP n d ≤ (jetCost 3+7)*s ∧ muP n d ≤ (jetCost 3+9)*s) ∧
    muCP n d ≤ 3*muP n d ∧ muP n d ≤ muCP n d+n^3 := by
  have hl := scores_bound ho hu h
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc : muCP n d ≤ jetCost 3*s + 7*n*d := by
    unfold scoreBound traceCost at hl
    nlinarith only [hl, Nat.mul_le_mul_left n hd, Nat.mul_le_mul_right d hn]
  have hp := (cp_to_scalar n d).trans (Nat.add_le_add_right hc (n^3))
  refine ⟨hc,hp,?_,scalar_to_cp _ _,cp_to_scalar _ _⟩
  intro hn' hd'
  have hx := basic_lower hn' ho hu h
  have hy := (Nat.mul_le_mul_left n hd').trans hx
  have hz := tensor_lower ho hu h
  have hw : n^3 ≤ 2*s := by
    have hh : n ≤ s := le_trans (by nlinarith : n ≤ n*n) hx
    omega
  constructor <;> nlinarith only [hc,hp,hy,hw]

end Nonscalar

end MatrixComplexity.TensorAttention
