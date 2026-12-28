import MatrixComplexityLean.ClippingMarkedCoordinates

/-! # A common differentiated program for every recovered output -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping.Marked

open CircuitWork Set MatrixProductVerification.ReverseCompiler
open scoped Matrix

variable {m n L s : ℕ} {I : Type} [Fintype I]

theorem ratio (F W : BlockMap n L I) (z : Data (Free m n L)) (g : Data (Free m n L))
    (hg : ∀ p, g p = deriv (fun t : ℝ => (target F W (shift z p t) ())^2 / 2) 0)
    (p : Block m n n) (hu : 0 < u z p.1) :
    g (aux p.1) ≠ 0 ∧ z (aux p.1) * g (coord p) / g (aux p.1) = recovered F W z p := by
  rcases p with ⟨e,i,j⟩
  have hr := markedBatchScalar_half_square_derivative_ratio (u z) (H F W z) e hu
    (W (A z e) (B z e) * Matrix.single i j (1:ℝ))
  simp only [frobeniusPair_mul_single] at hr
  simp only [hg,shift_aux,shift_coord]
  exact hr

theorem recover (F W : BlockMap n L I)
    (h : Solves univ (target (m := m) F W) s) (hs : 1 ≤ s) (hc : m*(n*n) ≤ 2*s) :
    ∃ V : Set (Data (Free m n L)), IsOpen V ∧ V.Nonempty ∧ EAC V (recovered F W) (22*s) := by
  obtain ⟨tree,ht,he⟩ := h
  let U := ⋂ e : Fin m, {z : Data (Free m n L) | 0 < u z e}
  have ho : IsOpen U := isOpen_iInter_of_finite (fun e => isOpen_lt continuous_const (by unfold u; fun_prop))
  have hu : U.Nonempty := ⟨fun _ => 1,mem_iInter.mpr (fun _ => (zero_lt_one : (0:ℝ) < 1))⟩
  obtain ⟨V,c,hsub,ho',hv,hw,hval⟩ :=
    tree.exists_compiled_squareGradient (target F W) () ho hu (fun z _ => he z trivial)
  have hratio (z : Data (Free m n L)) (hz : z ∈ V) (p : Block m n n) :=
    ratio F W z (c.value z) (hval z hz).2 p (mem_iInter.mp (hsub hz) p.1)
  let e := Fintype.equivFin (Block m n n)
  let w : Fin (Fintype.card (Block m n n)) → Free m n L × Free m n L × Free m n L := fun i => (aux (e.symm i).1, coord (e.symm i), aux (e.symm i).1)
  let d := ratioFamily c _ w
  obtain ⟨_,heq,hd,hreg⟩ := ratioFamily_spec c _ w
  refine ⟨V,ho',hv, d.view (Sum.inl ∘ e),?_,by simp,?_⟩
  · rw [Code.arithmeticCount_view]
    simp only [Block,Fintype.card_prod,Fintype.card_fin] at hd
    exact hd.trans_le (by omega)
  · intro z hz
    rw [Code.regularAt_view]
    refine ⟨hreg z (hval z hz).1 (fun i => (hratio z hz (e.symm i)).1),?_⟩
    funext p
    rw [Code.value_view]
    change d.value z (.inl (e p)) = _
    exact (heq z (e p)).trans (by simpa only [w,Equiv.symm_apply_apply] using (hratio z hz p).2)

end MatrixComplexity.PerExampleGradientClipping.Marked
