import MatrixComplexityLean.VerificationGateRegularity

/-! # Local one-array dependence eliminates mixed Taylor coefficients -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {n : ℕ}

/-- Along a fixed path we give away every gate whose value is locally
a function of one array alone, even allowing algebraic cancellation. -/
def Unilateral (side : X → Bool) (P : Program X n) (k : Fin n) : Prop :=
  ∃ b : Bool, ∀ x, P.StandardRegularAt x → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    (∀ i, side i = b → y i = z i) → P.eval y k = P.eval z k

open Classical in
def mixedFee (side : X → Bool) (P : Program X n) (g : Gate X n) :=
  if Unilateral side (P.push g) 0 then 0 else g.nonlinearCost

def mixedCount (side : X → Bool) : {n : ℕ} → Program X n → ℕ
  | _, .empty => 0
  | _, .push P g => mixedCount side P + mixedFee side P g

theorem mixed_zero (side : X → Bool) (P : Program X n) (k : Fin n)
    (hu : Unilateral side P k) (x : X → ℝ) (hx : P.StandardRegularAt x)
    (l : X → I → ℝ) (r : X → J → ℝ)
    (hl : ∀ a, side a = false → ∀ i, l a i = 0)
    (hr : ∀ a, side a = true → ∀ j, r a j = 0) :
    (P.evalJet x l r k).mixed = 0 := by
  obtain ⟨b,h⟩ := hu
  obtain ⟨U,hU,hf⟩ := h x hx
  funext i j
  let f (p : ℝ × ℝ) := fun a => x a + p.1 * l a i + p.2 * r a j
  have hc : Continuous f := by unfold f; fun_prop
  have hm : f (0,0) = x := by ext; simp [f]
  obtain ⟨S,hS,T,hT,hn⟩ := mem_nhds_prod_iff.mp
    (hc.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (f (0,0)) by rwa [hm]))
  have he := (P.evalJet_realizes x l r i j (P.hasDerivativeDataAt_of_standardRegularAt x hx) k).mixed.deriv
  let d (t : ℝ) := deriv (fun s => P.eval (f (s,t)) k) 0
  change deriv d 0 = _ at he
  rw [← he]
  suffices ∃ c : ℝ, d =ᶠ[𝓝 (0:ℝ)] (fun _ => c) by
    obtain ⟨c,hc⟩ := this
    exact (hc.deriv_eq).trans (by simp)
  cases b
  · refine ⟨0,?_⟩
    filter_upwards [hT] with t ht
    have hconst : (fun s => P.eval (f (s,t)) k) =ᶠ[𝓝 (0:ℝ)]
        fun _ => P.eval (f (0,t)) k := by
      filter_upwards [hS] with s hs
      apply hf _ (hn ⟨hs,ht⟩) _ (hn ⟨mem_of_mem_nhds hS,ht⟩)
      intro a ha
      simp [f,hl _ ha]
    exact hconst.deriv_eq.trans (by simp)
  · refine ⟨d 0,?_⟩
    filter_upwards [hT] with t ht
    have heq : (fun s => P.eval (f (s,t)) k) =ᶠ[𝓝 (0:ℝ)]
        fun s => P.eval (f (s,0)) k := by
      filter_upwards [hS] with s hs
      apply hf _ (hn ⟨hs,ht⟩) _ (hn ⟨hs,mem_of_mem_nhds hT⟩)
      intro a ha
      simp [f,hr _ ha]
    exact heq.deriv_eq

end MatrixComplexity.BatchedTop1
