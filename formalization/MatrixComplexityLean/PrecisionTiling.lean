import MatrixComplexityLean.PrecisionImage

/-! # Four coordinate restrictions and complex border rank -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

open MvPolynomial DeltaRule AsymptoticCosts

def tile {K : Type} [Zero K] {N D : ℕ} (f : Fin N ↪ Fin 2 × Fin m) (g : Fin D ↪ Fin 2 × Fin h)
    (T : Rows n m × Rows n h × Rows m h → K) (z : (Rows n N × Rows n D × Rows N D)) :=
  if (f z.1.2).1 = (f z.2.2.1).1 ∧ (g z.2.1.2).1 = (g z.2.2.2).1 then
    T ((z.1.1,(f z.1.2).2),(z.2.1.1,(g z.2.1.2).2),((f z.2.2.1).2,(g z.2.2.2).2))
  else 0

variable {N D : ℕ} (f : Fin N ↪ Fin 2 × Fin m) (g : Fin D ↪ Fin 2 × Fin h)

theorem tile_mm : tile (n:=n) f g (mm n m h) = mm n N D := by
  funext z
  have h₁ := f.injective.eq_iff (a:=z.1.2) (b:=z.2.2.1)
  have h₂ := g.injective.eq_iff (a:=z.2.1.2) (b:=z.2.2.2)
  rw [Prod.ext_iff] at h₁ h₂
  simp only [tile,mm]
  split_ifs <;> grind

theorem tile_rank {T : Rows n m × Rows n h × Rows m h → ℂ}
    (ht : CoefficientRankAtMost T r) : CoefficientRankAtMost (tile f g T) (4*r) := by
  obtain ⟨A,S,u,v,w,hs,hT⟩ := ht
  refine ⟨A × Pair 2,S ×ˢ Finset.univ,
    fun a z => if a.2.1=(f z.2).1 then u a.1 (z.1,(f z.2).2) else 0,
    fun a z => if a.2.2=(g z.2).1 then v a.1 (z.1,(g z.2).2) else 0,
    fun a z => if a.2=((f z.1).1,(g z.2).1) then w a.1 ((f z.1).2,(g z.2).2) else 0,?_,?_⟩
  · simp;omega
  intro z
  rw [tile,hT,Finset.sum_product]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h₁ : (f z.1.2).1=(f z.2.2.1).1
  · by_cases h₂ : (g z.2.1.2).1=(g z.2.2.2).1
    · simp [h₁,h₂]
    · simp [h₂,Ne.symm h₂]
  · simp [h₁,Ne.symm h₁]

include f g in
theorem border_tile (ht : Border (mm n m h) r) : Border (mm n N D) (4*r) := by
  let F := tile f g (MvPolynomial.X (σ:=Rows n m × Rows n h × Rows m h) (R:=ℂ))
  have he (v) : (fun i => eval v (F i)) = tile f g v := by
    funext z
    simp only [F,tile]
    split <;> simp
  intro p hp
  have hc : ∀ t ∈ {t | CoefficientRankAtMost t r}, eval t (aeval F p) = 0 := by
    intro t ht
    rw [sub_eval,he]
    exact hp _ (tile_rank f g ht)
  have hw := ht _ hc
  rwa [sub_eval,he,tile_mm] at hw

theorem bound_four (hn : 2 ≤ n) (hd : 2 ≤ d) :
    bound n n d ≤ 4*bound n (n-1) (d-1) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin 2 × Fin (n-1)) by simp; omega)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (Fin 2 × Fin (d-1)) by simp; omega)
  exact bound_le (border_tile f g (attained n _ _))

theorem transpose (h : Border (mm n n d) r) : Border (target n d) r := by
  let f (z : TensorCoordinates n d n) := (z.2.2,z.1,(z.2.1.2,z.2.1.1))
  have he : (fun z => mm n n d (f z)) = target n d := by
    funext z
    simp [mm,f,target,and_comm,and_left_comm,eq_comm]
  intro p hp
  have hh : ∀ T ∈ {T | CoefficientRankAtMost T r},
      eval T (aeval (fun z => MvPolynomial.X (R:=ℂ) (f z)) p) = 0 := by
    rintro T ⟨A,S,u,v,w,hs,ht⟩
    rw [sub_eval]
    simp only [eval_X]
    refine hp _ ⟨A,S,v,fun t y => w t (y.2,y.1),u,hs,fun z => ?_⟩
    dsimp only
    rw [ht]
    exact Finset.sum_congr rfl fun a _ => by simp [f]; ring
  have hv := h _ hh
  rw [sub_eval] at hv
  simp only [eval_X,he] at hv
  exact hv

end Hessian

end MatrixComplexity.AttentionPrecision
