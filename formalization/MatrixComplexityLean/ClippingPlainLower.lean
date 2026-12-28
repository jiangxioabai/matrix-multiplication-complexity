import MatrixComplexityLean.ClippingCosts
import MatrixComplexityLean.ClippingProgramTranslation
import MatrixComplexityLean.CircuitLocalRank
import MatrixComplexityLean.CircuitMatrixProducts

/-! # Lower bounds from the stacked product on a neutral neighborhood -/

noncomputable section

namespace MatrixComplexity.CircuitWork

open Set DeltaRule BilinearAlgorithms
open scoped Matrix

variable {a b c s : ℕ}

abbrev RectDecomp (a b c s : ℕ) := CoefficientDecomposition
  (rectangularCoefficients (I := Fin a) (J := Fin b) (K := Fin c)) (Fin s)

theorem local_matrix_decomposition {X : Type} [Fintype X] {V : Set (Data X)}
    (ho : IsOpen V) (hv : V.Nonempty)
    (left : Data X → Matrix (Fin a) (Fin b) ℝ) (right : Data X → Matrix (Fin b) (Fin c) ℝ)
    (l : Fin a × Fin b → Data X) (r : Fin b × Fin c → Data X)
    (hl : ∀ z i j u v, left (slice z (l i) (r j) u v) = left z + u • Matrix.single i.1 i.2 (1:ℝ))
    (hr : ∀ z i j u v, right (slice z (l i) (r j) u v) = right z + v • Matrix.single j.1 j.2 (1:ℝ))
    (h : EAC V (fun z (p : Fin a × Fin c) => (left z * right z) p.1 p.2) s) :
    Nonempty (RectDecomp a b c (2*s)) := by
  have hk := affine_rank ho hv h l r (fun e => rectangularCoefficients e.1 e.2.1 e.2.2)
  have he (z : Data X) (i : Fin a × Fin b) (j : Fin b × Fin c) (k : Fin a × Fin c) :
      ∃ (f : ℝ → ℝ) (g : ℝ), ∀ u v,
        (left (slice z (l i) (r j) u v) * right (slice z (l i) (r j) u v)) k.1 k.2 =
        f v + u * (g + v * rectangularCoefficients i j k) := by
    let P := Matrix.single i.1 i.2 (1:ℝ)
    let Q := Matrix.single j.1 j.2 (1:ℝ)
    refine ⟨fun v => (left z * (right z + v • Q)) k.1 k.2, (P * right z) k.1 k.2,?_⟩
    intro u v
    rw [hl,hr,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add P,Matrix.mul_smul,
      ← matrix_unit_product i j k]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,P,Q]
  obtain ⟨ι,S,A,B,C,hs,hv⟩ := hk he
  obtain ⟨A',B',C',heq⟩ := exists_fin_rank_terms_of_card_le S hs A B C
  exact ⟨⟨A',B',C',fun i j k => (hv (i,j,k)).trans (heq i j k)⟩⟩

end MatrixComplexity.CircuitWork

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork Set MatrixProductVerification.ReverseCompiler
open scoped Matrix

variable {m T d s : ℕ} {X Y : Type}

theorem Solves.local_eac [Fintype X] {U : Set (Data X)} {F : Data X → Data Y}
    (h : Solves U F s) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ EAC V F (3*s) := by
  obtain ⟨T,ht,he⟩ := h
  obtain ⟨b,ρ,n,P,out,_,hp,_,hr,_,hv,_,hw⟩ := T.exists_frozen F ho hu he
  rw [clippingProgramCost_eq_arithmeticCount] at hw
  refine ⟨Metric.ball b ρ,Metric.isOpen_ball,⟨b,Metric.mem_ball_self hp⟩,
    (translateSquareRoots P).view out,?_,by simp,?_⟩
  · rw [Code.arithmeticCount_view]
    exact (translateSquareRoots_cost P).trans (Nat.mul_le_mul_left _ (hw.trans ht))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := translateSquareRoots_spec P x (hr x hx)
    exact ⟨(Code.regularAt_view ..).mpr h₁,funext fun i =>
      (h₂ (out i)).trans (congrFun (hv x hx) i)⟩

def leftStack (z : Data (Input m T d)) : Matrix (Fin d) (Fin (m*T)) ℝ :=
  fun i k => z (.inl ((finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2,i))
def rightStack (z : Data (Input m T d)) : Matrix (Fin (m*T)) (Fin d) ℝ :=
  fun k j => z (.inr ((finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2,j))

theorem plain_lower {U : Set (Data (Input m T d))} (ho : IsOpen U) (hu : U.Nonempty)
    (h : Solves U (plain m T d) s) : Nonempty (RectDecomp d (m*T) d (6*s)) := by
  obtain ⟨V,hV,hv,hc⟩ := h.local_eac ho hu
  let l (i : Fin d × Fin (m*T)) : Data (Input m T d) := Sum.elim
    (fun p => Matrix.single i.1 i.2 (1:ℝ) p.2.2 (finProdFinEquiv (p.1,p.2.1))) (fun _ => 0)
  let r (j : Fin (m*T) × Fin d) : Data (Input m T d) := Sum.elim (fun _ => 0)
    (fun p => Matrix.single j.1 j.2 (1:ℝ) (finProdFinEquiv (p.1,p.2.1)) p.2.2)
  rw [show 6*s = 2*(3*s) by ring]
  apply local_matrix_decomposition hV hv leftStack rightStack l r
  · intro z i j u v
    ext
    simp only [leftStack,slice,l,r,Sum.elim_inl,Prod.mk.eta,Equiv.apply_symm_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_zero,add_zero]
  · intro z i j u v
    ext
    simp only [rightStack,slice,l,r,Sum.elim_inr,Prod.mk.eta,Equiv.apply_symm_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_zero,add_zero]
  · apply hc.congr
    intro z p
    unfold plain
    rw [Matrix.mul_apply,Matrix.mul_apply]
    symm
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun k : Fin m × Fin T => z (.inl (k.1,k.2,p.1)) * z (.inr (k.1,k.2,p.2)))

theorem full_lower (h : Solves univ (full m T d) s) : Nonempty (RectDecomp d (m*T) d (6*s)) := by
  obtain ⟨V,ho,hv,he⟩ := neutral m T d
  exact plain_lower ho hv ((h.restrict (subset_univ V)).congr (fun z hz => congrFun (he z hz)))

theorem single_feature_lower (h : Solves univ (first m T 1) s) :
    Nonempty (RectDecomp 1 (m*T) 1 (6*s)) := by
  apply full_lower
  apply (h.view (fun _ => ())).congr
  intro z _ p
  exact congrArg (full m T 1 z) (Subsingleton.elim _ _)

end MatrixComplexity.PerExampleGradientClipping
