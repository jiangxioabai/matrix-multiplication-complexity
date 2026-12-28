import MatrixComplexityLean.TopCombinedPath
import MatrixComplexityLean.TopThreshold

/-! # Opposite calls and local constancy of discrete register outputs -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {F : Data X → Data Y} {tree : ArithmeticDecisionTree X 0}

theorem Solves.near {D : Set (Data X)} (hs : Solves tree D F) (hf : FiniteOutput F)
    {P : ArithmeticPath X} (hp : P ∈ tree.paths .empty []) {x : Data X} (hx : x ∈ D)
    (hpx : P.realized x) :
    ∀ᶠ z in 𝓝 x, z ∈ D → P.realized z → F z = F x := by
  obtain ⟨C,hc⟩ := hf
  have h : ∀ᶠ z in 𝓝 x, ∀ i, ∀ c : C, P.program.eval z i = c → P.program.eval x i = c := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun c => ?_
    by_cases he : P.program.eval x i = c
    · exact Eventually.of_forall fun _ _ => he
    have he' := (P.program.contDiffAt_eval (order := 1) x hpx.1 i).continuousAt
    filter_upwards [he'.eventually_ne he] with z hz
    exact fun h => (hz h).elim
  filter_upwards [h] with z hz
  exact fun hD hpz => hs.finite_output hc hp hD hx hpz hpx fun i c h => hz i ⟨c,h⟩

def opposite (u : Data (I ⊕ J)) := Sum.elim (fun i => -u (.inl i)) (fun j => u (.inr j))

theorem opposite_continuous : Continuous (opposite (I := I) (J := J)) := by
  apply continuous_pi
  rintro (i|j) <;> simp only [opposite,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem opposite_value (T : Tensor I J L) (u : Data (I ⊕ J)) :
    joinedValue T (opposite u) = -joinedValue T u := by
  funext k
  simp [joinedValue,bilinearValue,opposite,Finset.sum_neg_distrib]

def oppWire (w : Wire (Triple I J L)) : Wire (Triple I J L) :=
  match w with
  | .fixed c => .fixed c
  | .take (.inl (.inr j)) => .take (.inl (.inr j))
  | .neg (.inl (.inr j)) => .neg (.inl (.inr j))
  | v => v.flip

theorem opp_read (w : Wire (Triple I J L)) (u : Data (I ⊕ J)) (z : Data L) :
    Wire.read (Sum.elim u z) (oppWire w) = Wire.read (Sum.elim (opposite u) (-z)) w := by
  rcases w with c|((i|j)|k)|((i|j)|k) <;> simp [oppWire,opposite,Wire.flip,Wire.read]

/-- An encoding and a Boolean decoder for a neighborhood of the
graph. We only freeze the decoder on the two chosen paths. -/
theorem opposite_calls (wilkie : Wilkie)
    (T : Tensor I J L) (hs : Solves tree univ F) (hf : FiniteOutput F)
    (w : X → Wire (Triple I J L)) (p : Data Y → Prop) (D : Set (Data (Triple I J L)))
    (ho : IsOpen D) (hz : 0 ∈ D)
    (hw : ∀ u z, Sum.elim u z ∈ D → (p (F (Wire.encode w u z)) ↔
      ∀ j, joinedValue T u j ≤ z j)) :
    ∃ P ∈ tree.paths .empty [], ∃ Q ∈ tree.paths .empty [], ∃ x y,
      P.realized x ∧ Q.realized y ∧ Border T (6 * (nonlinear P + nonlinear Q)) := by
  let Z := Data (I ⊕ J) × Data L
  let a (q : Z) := Sum.elim q.1 q.2
  let b (q : Z) := Sum.elim (opposite q.1) (-q.2)
  let f (q : Z) := Wire.encode w q.1 q.2
  let g (q : Z) := Wire.encode w (opposite q.1) (-q.2)
  let graph (u : Data (I ⊕ J)) := (u,joinedValue T u)
  have cg : Continuous graph := continuous_id.prodMk (joinedValue_continuous T)
  have ca : Continuous a := read_continuous
  have co := (opposite_continuous (I := I) (J := J) |>.comp
    (continuous_fst (Y := Data L))).prodMk continuous_snd.neg
  have cb : Continuous b := read_continuous.comp co
  have cf : Continuous f := Wire.encode_continuous w
  have ch : Continuous g := cf.comp co
  let E := a ⁻¹' D ∩ b ⁻¹' D
  have he : IsOpen E := (ho.preimage ca).inter (ho.preimage cb)
  have hn : (graph ⁻¹' E).Nonempty := by
    have h0 : a (graph 0) = 0 := by
      funext i; cases i <;> simp [a,graph,joinedValue,bilinearValue]
    have h1 : b (graph 0) = 0 := by
      funext i; rcases i with (i|j)|k <;> simp [b,graph,opposite,joinedValue,bilinearValue]
    exact ⟨0,show a (graph 0) ∈ D by rwa [h0],show b (graph 0) ∈ D by rwa [h1]⟩
  have hfg (q : Z) (hq : q ∈ E) :
      p (F (f q)) ∧ p (F (g q)) ↔ q.2 = joinedValue T q.1 := by
    unfold f g
    rw [hw _ _ hq.1,hw _ _ hq.2,opposite_value]
    simp only [Pi.neg_apply,neg_le_neg_iff]
    exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨le_of_eq h.symm,le_of_eq h⟩⟩
  obtain ⟨P,hP,U,hU,hu,hsu,hfP⟩ := freeze_path tree _ (cf.comp cg)
    (he.preimage cg) hn (fun _ _ => hs.1 _ trivial)
  obtain ⟨Q,hQ,V,hV,⟨x,hx⟩,hsv,hgQ⟩ := freeze_path tree _ (ch.comp cg)
    hU hu (fun _ _ => hs.1 _ trivial)
  have hf' : P.realized (f (graph x)) := hfP x (hsv hx)
  have hg' : Q.realized (g (graph x)) := hgQ x hx
  have hx' : graph x ∈ E := hsu (hsv hx)
  obtain ⟨R,hnl,hR⟩ := combined_path P Q w (oppWire ∘ w)
  refine ⟨P,hP,Q,hQ,_,_,hf',hg',?_⟩
  rw [← hnl]
  refine local_graph_border wilkie R id T x ?_
  filter_upwards [cf.continuousAt.preimage_mem_nhds (hs.near hf hP (mem_univ _) hf'),
    ch.continuousAt.preimage_mem_nhds (hs.near hf hQ (mem_univ _) hg'),
    he.mem_nhds hx',continuous_fst.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)]
    with ⟨u,z⟩ h₁ h₂ h₃ h₄
  change R.realized (Sum.elim u z) ↔ z = joinedValue T u
  rw [hR]
  simp only [Function.comp_apply,opp_read]
  change P.realized (f (u,z)) ∧ Q.realized (g (u,z)) ↔ _
  constructor
  · rintro ⟨hp,hq⟩
    apply (hfg _ h₃).mp
    rw [h₁ trivial hp,h₂ trivial hq]
    exact (hfg _ hx').mpr rfl
  · rintro rfl
    exact ⟨hfP _ (hsv h₄),hgQ _ h₄⟩

end MatrixComplexity.BatchedTop1
