import MatrixComplexityLean.CacheFreeCoefficients

/-! # The second derivative in the lifting lemma (step 4) -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open MatrixProductVerification AnalyticRank BilinearAlgorithms Tame

variable {X I J O : Type} {n : ℕ}

private abbrev Pair (I J : Type) := Vec I × Vec J
private def space (S : Finset (Pair I J)) :=
  Submodule.span ℝ ((fun w : Pair I J => product w.1 w.2) '' (S : Set _))

private def Varies (S : Finset (Pair I J)) (f : I → ℝ → Vec J) : Prop :=
  ∃ H ∈ space S, ∀ i j, HasDerivAt (fun t => f i t j) (H i j) 0

variable {S T : Finset (Pair I J)} {a b : I → ℝ → Vec J}

private theorem Varies.mono (h : Varies S a) (hST : S ⊆ T) : Varies T a := by
  obtain ⟨H,hH,h⟩ := h
  exact ⟨H, Submodule.span_mono (Set.image_mono hST) hH,h⟩

private theorem Varies.constant (c : Vec J) : Varies S (fun _ _ => c) :=
  ⟨0,(space S).zero_mem,fun _ _ => hasDerivAt_const _ _⟩

private theorem Varies.add (ha : Varies S a) (hb : Varies S b) :
    Varies S (fun i t => a i t + b i t) := by
  obtain ⟨A,hA,da⟩ := ha
  obtain ⟨B,hB,db⟩ := hb
  exact ⟨_,(space S).add_mem hA hB,fun i j => (da i j).add (db i j)⟩

private theorem Varies.sub (ha : Varies S a) (hb : Varies S b) :
    Varies S (fun i t => a i t - b i t) := by
  obtain ⟨A,hA,da⟩ := ha
  obtain ⟨B,hB,db⟩ := hb
  exact ⟨_,(space S).sub_mem hA hB,fun i j => (da i j).sub (db i j)⟩

private theorem Varies.scale (ha : Varies S a) {z : I → ℝ → ℝ}
    {z₀ : ℝ} {a₀ : Vec J} {dz : Vec I}
    (ha₀ : ∀ i, a i 0 = a₀) (hz₀ : ∀ i, z i 0 = z₀)
    (hd : ∀ i, HasDerivAt (z i) (dz i) 0) (hx : (dz,a₀) ∈ S) :
    Varies S (fun i t => z i t • a i t) := by
  obtain ⟨A,hA,da⟩ := ha
  have hm : product dz a₀ ∈ space S :=
    Submodule.subset_span (Set.mem_image_of_mem _ hx)
  refine ⟨_,(space S).add_mem hm ((space S).smul_mem z₀ hA),fun i j => ?_⟩
  have h := (hd i).mul (da i j)
  rw [ha₀, hz₀] at h
  exact h

private theorem forward_varies (r : X → Vec J) (P : Program X n)
    (z : I → ℝ → Vec (Slots n)) (z₀ : Vec (Slots n)) (dz : Slots n → Vec I)
    (hz : ∀ i, z i 0 = z₀) (hd : ∀ l i, HasDerivAt (fun t => z i t l) (dz l i) 0) :
    ∃ S : Finset (Pair I J), S.card ≤ P.rankBudget ∧
      ∀ g, Varies S (fun i t => forward r P (z i t) g) := by
  classical
  induction P with
  | empty => exact ⟨∅, by simp, fun i => Fin.elim0 i⟩
  | @push k prev gate ih =>
    let d (p : Slots k) := dz (p.1.succ,p.2)
    let y (i : I) (t : ℝ) := tailSlots (z i t)
    let v (i : I) (t : ℝ) := forward r prev (y i t)
    let u := forward r prev (tailSlots z₀)
    obtain ⟨S,hs,hv⟩ := ih y (tailSlots z₀) d (fun i => by simp [y,hz])
      (fun l => hd (l.1.succ,l.2))
    let w (e : Bool) (g : Fin k) : Pair I J := (dz (0,e),u g)
    have hit {T : Finset (Pair I J)} (hst : S ⊆ T) (e : Bool) (g : Fin k)
        (hw : w e g ∈ T) : Varies T (fun i t => z i t (0,e) • v i t g) :=
      ((hv g).mono hst).scale (fun i => by simp [y,hz,u]) (z₀:=z₀ (0,e))
        (fun i => by rw [hz]) (hd (0,e)) hw
    have keep {T : Finset (Pair I J)} (g : Gate X k) (hst : S ⊆ T)
        (hc : T.card ≤ (prev.push g).rankBudget)
        (hm : Varies T (fun i t => fwdGate r (z i t) (v i t) g)) :
        ∃ U : Finset (Pair I J), U.card ≤ (prev.push g).rankBudget ∧
          ∀ p, Varies U (fun i t => forward r (prev.push g) (z i t) p) :=
      ⟨T,hc,fun p => Fin.cases hm (fun a => (hv a).mono hst) p⟩
    cases gate with
    | constant c => exact keep (.constant c) (T:=S) (fun _ h => h) hs (.constant 0)
    | input x => exact keep (.input x) (T:=S) (fun _ h => h) hs (.constant (r x))
    | add a b => exact keep (.add a b) (T:=S) (fun _ h => h) hs ((hv a).add (hv b))
    | sub a b => exact keep (.sub a b) (T:=S) (fun _ h => h) hs ((hv a).sub (hv b))
    | unary op a =>
      have ht := Finset.subset_insert (w false a) S
      exact keep (.unary op a) ht ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hs 1))
        (hit ht false a (Finset.mem_insert_self _ _))
    | binary op a b =>
      let T := insert (w false a) (insert (w true b) S)
      have ht : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      refine keep (.binary op a b) ht ?_ ((hit ht false a (Finset.mem_insert_self _ _)).add
        (hit ht true b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have hh := Finset.card_insert_le (w false a) (insert (w true b) S)
      have hh' := Finset.card_insert_le (w true b) S
      dsimp [T,Program.rankBudget,Gate.rankCost]
      omega

theorem forward_rank (r : X → Vec J) (P : Program X n) (out : O → Fin n)
    (z : I → ℝ → Vec (Slots n)) (z₀ : Vec (Slots n)) (dz : Slots n → Vec I)
    (hz : ∀ i, z i 0 = z₀) (hd : ∀ l i, HasDerivAt (fun t => z i t l) (dz l i) 0)
    (H : I × J × O → ℝ) (ho : ∀ i j o,
      HasDerivAt (fun t => forward r P (z i t) (out o) j) (H (i,j,o)) 0) :
    CoefficientRankAtMost H (2 * P.nonlinearCount) := by
  classical
  obtain ⟨S,hs,hv⟩ := forward_varies r P z z₀ dz hz hd
  let u := fun t : S => product t.val.1 t.val.2
  have hu : Submodule.span ℝ (Set.range u) = space S := by
    unfold space
    congr 1
    ext f
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  have hex (o : O) : ∃ c : S → ℝ, ∀ i j, H (i,j,o) = (∑ t, c t • u t) i j := by
    obtain ⟨B,hB,h⟩ := hv (out o)
    rw [← hu, Submodule.mem_span_range_iff_exists_fun] at hB
    obtain ⟨c,hc⟩ := hB
    refine ⟨c, fun i j => ?_⟩
    rw [hc]
    exact (ho i j o).unique (h i j)
  choose c hc using hex
  refine ⟨S,Finset.univ,fun t => t.val.1,fun t => t.val.2,fun t o => c o t,?_,?_⟩
  · simpa using hs.trans P.rankBudget_le_twice_nonlinearCount
  · rintro ⟨i,j,o⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, product, mul_comm] using hc o i j

end MatrixComplexity.TransformerCacheUpdates
