import MatrixComplexityLean.CacheModel
import MatrixComplexityLean.CacheLifting

/-! # The single-coordinate obstruction and the first-layer lower bound -/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates

open FirstOrder MatrixProductVerification AnalyticRank Tame CircuitWork Set Filter

variable {N d n m p k s L r c : ℕ} {arb : Bool}

theorem first_layer_lower (wilkie : Wilkie)
    (hL : 0 < L) (hk : k ≤ N)
    (hh : UpdateBound L k N d arb false s) : rectRank k d d ≤ 2*s := by
  obtain ⟨A,inst,F,om⟩ := wilkie
  have hd : NoPolynomialRelation (id : Vec (Ix k d) → Vec (Ix k d)) := by
    intro p hp
    exact MvPolynomial.funext fun u => by rw [map_zero]; exact hp u
  have ha : DefFamily A (id : Vec (Ix k d) → Vec (Ix k d)) := fun _ hx i => hx i
  obtain ⟨B,hB⟩ := (lifting_lemma F om hd ha d).exists
  let e := Fin.castLEEmb hk
  let W : ℕ → CacheLayer (Fin d) := fun _ => ⟨0,0,Matrix.of fun i j => B (i,j),0⟩
  have ht : Clock N (fun i : Fin N => i.val) :=
    ⟨Fintype.card_fin N,Fin.val_injective,fun i => i.isLt⟩
  have hc : EAC univ (updateMap L Fin.val e W 0) s :=
    hh Fin.val e ht (Fintype.card_fin _) (.inr fun _ => rfl) W 0
  apply hB s
  apply (hc.view fun q : Ix k d => (⟨0,hL⟩,true,e q.1,q.2)).congr
  intro u q
  simp [updateMap,projection,states,W,mm,Matrix.mul_apply]

theorem hard_clock (m n r : ℕ) :
    Clock (1+m+n+r) (hardTime : HardToken m n r → ℕ) := by
  constructor
  · simp [HardToken]; omega
  · rintro (a|a|a|a) (b|b|b|b) <;> simp [hardTime] <;> grind
  · rintro (a|a|a|a) <;> simp only [hardTime] <;> omega

def thirdBlock (ρ : ℝ) (r c : ℕ) (B : Vec (Ix m p)) (t : Vec Unit) (o : Ix n p) :=
  let X := hardInput (extraRows:=r) (extraCols:=c)
    (firstLayerBias (m:=m) (n:=n) (paperLambda (m:=m) ρ))
    (paperKey ρ) (Matrix.of fun i j => B (i,j)) 0
  thirdValueCache (X + scalarEdit (t ())) (queryToken o.1) (dataCoord o.2)

/-- Theorem 1.1 in its restricted form. The one real input is the change
in the first coordinate of the first token. Only the n by p block of V₃
is demanded. The size is in fact forced for almost every data block. -/
theorem third_block_obstruction (wilkie : Wilkie)
    (n m p r c : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ Transcendental ℚ ρ ∧
      ∀ᵐ B : Vec (Ix m p), ∀ s, EAC univ (thirdBlock (n:=n) ρ r c B) s → rectRank n m p ≤ 2*s := by
  obtain ⟨A,inst,F,om⟩ := wilkie
  obtain ⟨ρ,h₀,h₁,hρ⟩ := exists_transcendental_in_unit_interval
  let sc := paperLambda (m:=m) (n:=n) ρ
  let a := paperKey (m:=m) ρ
  let M := fun t : Vec Unit => fun u : Ix n m => hardAttentionMatrix sc a (t ()) u.1 u.2
  have hd : NoPolynomialRelation M := fun p hp =>
    paperHardAttention_noPolynomialRelation m n ρ hρ p (fun t => hp (fun _ => t))
  have ha : DefFamily A M := by
    intro Z x hx u
    have he (i j) : DefinableFun A univ (fun z => hardExpTable sc a (x z ()) i j) :=
      dexp F (definable_binary_comp F.ops.mul (A.definableFun_const _ (mem_univ _)) (hx ()))
    exact definable_binary_comp (f:=(· / ·)) F.ops.div (he u.1 u.2)
      (definable_binary_comp F.ops.add (A.definableFun_const _ (mem_univ _))
        (F.finsum Finset.univ (he u.1)))
  refine ⟨ρ,h₀,h₁,hρ,?_⟩
  filter_upwards [lifting_lemma F om hd ha p] with B hB
  intro s hs
  apply hB s
  apply hs.congr
  intro t o
  exact thirdValueCache_matrix_product (extraRows:=r) (extraCols:=c) sc (paperLambda_pos ρ h₀)
    (paperLambda_lt_one ρ h₀.le h₁) a (Matrix.of fun i j => B (i,j)) (t ()) o.1 o.2

def hardLayers (p c : ℕ) : ℕ → CacheLayer (HardFeature p c)
  | 0 => hardLayerOne p c
  | 1 => hardLayerTwo p c
  | _ => hardLayerThree p c

theorem third_layer_lower (wilkie : Wilkie)
    (hL : 3 ≤ L) (hk : k ≤ N) (hk₀ : 0 < k)
    (hN : 1 + m + n ≤ N) (hd : p + 4 ≤ d) (hh : UpdateBound L k N d arb false s) :
    rectRank n m p ≤ 2*s := by
  let r := N - (1+m+n)
  let c := d - (p+4)
  let T := HardToken m n r
  let D := HardFeature p c
  obtain ⟨ρ,_,_,_,H⟩ := third_block_obstruction wilkie n m p r c
  obtain ⟨B,hB⟩ := H.exists
  have ht : Clock N (hardTime : T → ℕ) := by
    have ht := hard_clock m n r
    rwa [show 1+m+n+r=N by dsimp [r]; omega] at ht
  obtain ⟨e,he⟩ := ht.first hk
  let X : Matrix T D ℝ := hardInput (firstLayerBias (m:=m) (paperLambda (m:=m) ρ))
    (paperKey ρ) (Matrix.of fun i j => B (i,j)) 0
  let u (t : Vec Unit) (q : Fin k × D) := scalarEdit (t ()) (e q.1) q.2
  have hu : DF u 0 := by
    apply aliases
    intro q
    by_cases h : e q.1 = editedToken ∧ q.2 = editCoord
    · exact .inl ⟨(),fun t => by simp [u,scalarEdit,h]⟩
    · exact .inr ⟨0,fun t => by simp [u,scalarEdit,h]⟩
  have hu' (t) : editMatrix e (u t) = scalarEdit (t ()) := by
    apply edit_eq _ _ _ (fun _ _ => rfl)
    intro a ha f
    have hn : a ≠ editedToken := by
      rintro rfl
      exact ha ⟨⟨0,hk₀⟩,ht.inj (he _)⟩
    simp [scalarEdit,hn]
  have hc : EAC univ (updateMap L hardTime e (hardLayers p c) X) s :=
    hh hardTime e ht (paddedHardLayout_card hN hd).2 (.inr he) _ X
  have h := (hu.asEAC univ).thenDo hc
  rw [zero_add] at h
  apply hB s
  apply (h.view fun o : Ix n p => (⟨2,hL⟩,true,queryToken o.1,dataCoord o.2)).congr
  intro t o
  unfold updateMap
  rw [hu']
  rfl

end MatrixComplexity.TransformerCacheUpdates
