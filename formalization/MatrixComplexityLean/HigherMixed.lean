import MatrixComplexityLean.HigherCounts

/-! # Exact symmetric differences on a smaller open set -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open ArithmeticFormula
variable {U : Set (Data (Input n d))} {x₀ : Data (Input n d)}
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar (Input n d) →ₗ[ℚ] ℝ}
  {mode : Kind}

def move (v w : Data (Fin n)) (t : ℝ) (x : Data (Input n d)) :=
  assign (Q x) (K₁ x) (K₂ x) (values x + t • v) (weights x + t • w)

theorem move_free (v w : Data (Fin n)) (t : ℝ) : DF (move (d:=d) v w t) (2*n) := by
  let f : Data (Input n d) → Data (Fin n ⊕ Fin n) := fun x => Sum.elim (values x) (weights x)
  have hf : DF f 0 := (read true univ (Sum.inr : Fin n ⊕ Fin n → Input n d)).congr
    (by rintro x (i|i) <;> rfl)
  have hg := hf.thenDo (df_translate (Sum.elim (-(t • v)) (-(t • w))))
  rw [zero_add,Fintype.card_sum,Fintype.card_fin,← two_mul] at hg
  apply (hg.keepInputs.view (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).congr
  rintro x (p|i|i)
  · rcases p with p|p|p <;> rfl
  · simp [move,assign,f,values]
  · simp [move,assign,f,weights]

theorem continuous_move (v w : Data (Fin n)) :
    Continuous (fun p : ℝ × Data (Input n d) => move v w p.1 p.2) := by
  apply continuous_pi
  rintro (i|i|i)
  · rcases i with i|i|i <;> simp only [move,assign,Sum.elim_inl,Sum.elim_inr,Q,K₁,K₂,Matrix.of_apply] <;>
      fun_prop
  · simp only [move,assign,values,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply]; fun_prop
  · simp only [move,assign,weights,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply]; fun_prop

theorem move_zero (v w : Data (Fin n)) (x : Data (Input n d)) : move v w 0 x = x := by
  simp only [move,zero_smul,add_zero]
  funext i
  rcases i with (i|i|i)|i|i <;> rfl

theorem allowed (v w : Data (Fin n)) (ho : IsOpen U) (hx : x₀ ∈ U) :
    ∃ t : ℝ, 0 < t ∧ ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      MapsTo (move v w t) V U ∧ MapsTo (move v w (-t)) V U := by
  have h := continuous_move (d:=d) v w
  have h₀ : Continuous (fun t => move v w t x₀) := h.comp (continuous_id.prodMk continuous_const)
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), move v w t x₀ ∈ U :=
    h₀.continuousAt (ho.mem_nhds (by simpa only [move_zero]))
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), move v w (-t) x₀ ∈ U :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using (continuous_neg.tendsto (0:ℝ))) h₁
  obtain ⟨t,⟨hp,hm⟩,ht⟩ := ((h₁.and h₂).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)) |>.and
    (eventually_mem_nhdsWithin (s:=Ioi 0))).exists
  have hv (t : ℝ) : IsOpen (move v w t ⁻¹' U) :=
    ho.preimage (show Continuous (move v w t) from h.comp (continuous_const.prodMk continuous_id))
  exact ⟨t,ht,_,ho.inter ((hv t).inter (hv (-t))),⟨hx,hp,hm⟩,
    fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2⟩

def readPair (mode : Kind) (v w : Data (Fin n)) (x : Data (Input n d)) :=
  normalizedPairAttention (scores mode x) v w

theorem mixed_pair (v w : Data (Fin n)) (ho : IsOpen U) (hx : x₀ ∈ U)
    (hc : EAC U (attention mode) s) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ EAC V (readPair mode v w) (3*s+8*n) := by
  obtain ⟨t,ht,V,hv,hm,hsub,h₁,h₂⟩ := allowed v w ho hx
  have hp := ((move_free v w t).asEAC V).compOn hc h₁
  have hn := ((move_free v w (-t)).asEAC V).compOn hc h₂
  let P (i : Fin n) : Formula (Fin n ⊕ Fin n ⊕ Fin n) :=
    .binary .mul (.scalar (2*t^2)⁻¹)
      (.binary .sub (.binary .add (.read (.inl i)) (.read (.inr (.inl i))))
        (.binary .mul (.scalar 2) (.read (.inr (.inr i)))))
  have hw : DF (fun x i => (P i).value x) (Fintype.card (Fin n)*4) :=
    df_formula_bound P (fun _ _ => rfl) (fun _ => le_rfl)
  have hh := (hp.pair (hn.pair (hc.restrict hsub))).thenDo (hw.asEAC univ)
  rw [Fintype.card_fin] at hh
  refine ⟨V,hv,hm,(hh.mono (by omega : 2*n+s+(2*n+s+s)+n*4 ≤ 3*s+8*n)).congr ?_⟩
  intro x i
  let r := scorePairProbability (scores mode x) i
  have η (u : ℝ) : attention mode (move v w u x) i =
      pairReadout r (values x + u • v) (weights x + u • w) := by cases mode <;> rfl
  simp only [P,Formula.value,Operation.value,Sum.elim_inl,Sum.elim_inr,η,
    pairReadout_affine_right,pairReadout_affine_left]
  change (2*t^2)⁻¹ * (_ - 2 * pairReadout r (values x) (weights x)) = pairReadout r v w
  field_simp; ring

end MatrixComplexity.TensorAttention
