import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.HigherSelection

/-! # Local lower bound from scalar Strassen outputs -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open RidgePrediction DeltaRule

variable {U : Set (Data (Input (m+1) d))} {x₀ : Data (Input (m+1) d)}
  {A : Chart U K}

theorem unweight {F : I × J × L → ℝ} {a : I → K} {b : J → K} {c : L → K}
    [Fintype I] [Fintype J] [Fintype L] (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hc : ∀ l, c l ≠ 0) (h : CoefficientRankAtMost (fun e =>
      algebraMap ℝ K (F e) * (a e.1 * b e.2.1 * c e.2.2)) s) :
    CoefficientRankAtMost F (4*s) := by
  obtain ⟨ι,t,u,v,w,ht,he⟩ := h
  refine descend (K:=K) F ⟨ι,t,fun i x => u i x / a x,fun i y => v i y / b y,
    fun i z => w i z / c z,ht,?_⟩
  rintro ⟨i,j,l⟩
  simp only [div_mul_div_comm,← Finset.sum_div]
  exact (eq_div_iff (mul_ne_zero (mul_ne_zero (ha i) (hb j)) (hc l))).mpr (he (i,j,l))

theorem rank_cost {p : ℕ} (h : CoefficientRankAtMost (fun e : Row n d × Row d p × Row n p =>
    rectangularCoefficients e.1 e.2.1 e.2.2) s) : rectRank n d p ≤ s := by
  obtain ⟨ι,t,u,v,w,ht,he⟩ := h
  obtain ⟨a,b,c,h⟩ := exists_fin_rank_terms_of_card_le t ht u v w
  exact rectRank_le ⟨⟨a,b,c,fun i j l => (he (i,j,l)).trans (h i j l)⟩⟩

theorem trace_rank [NeZero d]
    (ho : IsOpen U) (hc : IsPreconnected U) (hu : U.Nonempty)
    (he : EAC U (fun x (_ : Unit) => H x) s) : rectRank (m+1) m m ≤ 4*(12*s) := by
  obtain ⟨x₀,hx⟩ := hu
  obtain ⟨K,hK,hR,A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe ho hc hx
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  obtain ⟨D,ht,hd⟩ := axes (A:=A) ho hx (by
    intro θ
    obtain ⟨δ,hδ,hf⟩ := hA θ
    exact ⟨δ,ho,hx,hδ,hf⟩)
  have h := mixed_rank ho hx (show Twists A x₀ (D ∘ Sum.inl) (D ∘ Sum.inr ∘ Sum.inl)
      (D ∘ Sum.inr ∘ Sum.inr) from ⟨fun _ => ht _,fun _ => ht _,fun _ => ht _⟩) H he
  change CoefficientRankAtMost (fun e : Side m × Pair m × Side m =>
    extract D (A.val H) e.1 e.2.1 e.2.2) (12*s) at h
  simp_rw [select_trace hd] at h
  apply rank_cost
  exact unweight (fun i => factor_ne ⟨_,hx⟩ A (.inl i))
    (fun j => factor_ne ⟨_,hx⟩ A (.inr (.inl j)))
    (fun l => factor_ne ⟨_,hx⟩ A (.inr (.inr l))) h

theorem theorem_3_1 [NeZero d] {U : Set (Data (Input n d))}
    (hn : 2 ≤ n) (ho : IsOpen U) (hu : U.Nonempty)
    (he : EAC U (attention .strassen) s) :
    rectRank n (n-1) (n-1) ≤ 1152*s := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨V,hv,hc,hu',h⟩ := trace_work ho hu he
    have h₁ := trace_rank hv hc hu' h
    have h₂ := basic_lower hn ho hu he
    simp only [Nat.add_sub_cancel]
    have h₃ : m+1 ≤ s := le_trans (by nlinarith) h₂
    omega

end MatrixComplexity.TensorAttention
