import MatrixComplexityLean.CacheRankObstructions

/-! # A depth-two hard instance with k known edit positions (Appendix C.2) -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open FirstOrder MatrixProductVerification AnalyticRank Tame CircuitWork Filter Set

variable {N d n m p k s L : ℕ} {arb : Bool}

abbrev SplitRow (m n : ℕ) := Fin m ⊕ Fin n

def splitTime : SplitRow m n → ℕ := Sum.elim Fin.val fun i => m + i.val

theorem split_clock (m n : ℕ) : Clock (m+n) (splitTime : SplitRow m n → ℕ) := by
  constructor
  · simp [SplitRow]
  · rintro (i|i) (j|j) <;> simp [splitTime] <;> omega
  · rintro (i|i) <;> simp [splitTime] <;> omega

def columnEdit {F : Type} [DecidableEq F] (f : F) (x : Vec (Fin m)) :
    Matrix (SplitRow m n) F ℝ :=
  Matrix.of fun t g => Sum.elim (fun j => if g = f then x j else 0) (fun _ => 0) t

theorem early_edits {F : Type} [Fintype F] [DecidableEq F] (f : F) (hm : m ≤ k)
    (e : Fin k ↪ SplitRow m n) (he : ∀ i, splitTime (e i) = i.val) :
    ∃ u : Vec (Fin m) → Edit k F, DF u 0 ∧ ∀ x, editMatrix e (u x) = columnEdit f x := by
  let u (x : Vec (Fin m)) (p : Fin k × F) := columnEdit f x (e p.1) p.2
  refine ⟨u,aliases _ ?_,fun x => edit_eq _ _ _ (fun _ _ => rfl) ?_⟩
  · rintro ⟨i,g⟩
    cases hi : e i with
    | inl j =>
      by_cases h : g = f
      · exact .inl ⟨j,fun _ => by simp [u,columnEdit,hi,h]⟩
      · exact .inr ⟨0,fun _ => by simp [u,columnEdit,hi,h]⟩
    | inr j => exact .inr ⟨0,fun _ => by simp [u,columnEdit,hi]⟩
  · rintro (i|i) h g
    · exact False.elim (h ⟨Fin.castLE hm i,(split_clock m n).inj (he _)⟩)
    · rfl

abbrev SplitCol (p : ℕ) := Fin 2 ⊕ Fin p

def twoInput (a : Vec (Fin n)) (B : Vec (Ix m p)) : Matrix (SplitRow m n) (SplitCol p) ℝ :=
  Matrix.of fun t f => match t,f with
    | .inl j,.inr k => B (j,k)
    | .inr i,.inl l => if l = 0 then a i else 0
    | _,_ => 0

def twoLayers (p : ℕ) : ℕ → CacheLayer (SplitCol p)
  | 0 => ⟨routeChannel (.inl 0) (.inl 0),routeChannel (.inl 1) (.inl 0),1,1⟩
  | _ => ⟨0,1,1,1⟩

def rowMass (i : Fin n) : ℝ := ∑ j : Fin n, if j.val ≤ i.val then (1:ℝ) else 0

def twoFamily (a : Vec (Fin n)) (x : Vec (Fin m)) :=
  normalizePositiveRows rowMass (fun u : Ix n m => Real.exp (a u.1 * x u.2))

theorem second_layer_identity (a : Vec (Fin n)) (B : Vec (Ix m p)) (x : Vec (Fin m))
    (i : Fin n) (f : Fin p) :
    let Y := twoInput a B + columnEdit (.inl 1) x
    (twoLayers p 0).hidden splitTime Y (.inr i) (.inr f) = mm (twoFamily a x) B (i,f) := by
  let Y := twoInput a B + columnEdit (.inl 1) x
  let S := (twoLayers p 0).scores Y
  have hs (j) : S (.inr i) j = Y (.inr i) (.inl 0) * Y j (.inl 1) :=
    routed_scores Y (.inl 0) (.inl 1) (.inl 0) _ _
  have hu (j : Fin m) : maskedWeight splitTime S (.inr i) (.inl j) = Real.exp (a i * x j) := by
    have h : splitTime (Sum.inl j : SplitRow m n) ≤ splitTime (Sum.inr i : SplitRow m n) := by
      simp [splitTime]; omega
    simp [maskedWeight,h,hs,Y,twoInput,columnEdit]
  have hv (j : Fin n) : maskedWeight splitTime S (.inr i) (.inr j) =
      if j.val ≤ i.val then 1 else 0 := by
    simp [maskedWeight,splitTime,hs,Y,twoInput,columnEdit]
  have hD : ∑ j, maskedWeight splitTime S (.inr i) j =
      rowMass i + ∑ j, Real.exp (a i * x j) := by
    rw [Fintype.sum_sum_type]
    simp only [hu,hv,rowMass,add_comm]
  change (twoLayers p 0).hidden splitTime Y (.inr i) (.inr f) = _
  change (Y + causalWeightMatrix splitTime S * (Y * (1 : Matrix (SplitCol p) (SplitCol p) ℝ)) *
    (1 : Matrix (SplitCol p) (SplitCol p) ℝ)) (.inr i) (.inr f) = _
  rw [Matrix.mul_one,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [causalWeightMatrix,Matrix.of_apply,hD,hu]
  simp [Y,twoInput,columnEdit,mm,twoFamily,normalizePositiveRows]

theorem second_layer_lower (wilkie : Wilkie)
    (hL : 2 ≤ L) (hk : k ≤ N) (hm : m ≤ k)
    (hN : m+n = N) (hd : p+2 = d) (hh : UpdateBound L k N d arb false s) :
    rectRank n m p ≤ 2*s := by
  obtain ⟨A,inst,F,om⟩ := wilkie
  obtain ⟨ρ,_,_,hρ⟩ := exists_transcendental_in_unit_interval
  let a := paperLambda (m:=m) (n:=n) ρ
  have hc (i : Fin n) : 0 < rowMass i := by
    apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨i,Finset.mem_univ _,by simp⟩
  have hE : NoPolynomialRelation (fun x : Vec (Fin m) => fun u : Ix n m =>
      Real.exp (a u.1 * x u.2)) := by
    intro q hq
    apply paperExpTable_noPolynomialRelation m n ρ hρ
    intro t
    simpa only [hardExpTable,Matrix.of_apply,a,mul_assoc] using
      hq (fun j => paperKey ρ j * t)
  have hdense : NoPolynomialRelation (twoFamily (m:=m) a) :=
    normalizePositiveRows_noPolynomialRelation _ hc _ hE (fun _ _ => (Real.exp_pos _).le)
  have hdef : DefFamily A (twoFamily (m:=m) a) := by
    intro Z x hx u
    have he (j) : DefinableFun A univ (fun z => Real.exp (a u.1 * x z j)) :=
      dexp F (definable_binary_comp F.ops.mul (A.definableFun_const _ (mem_univ _)) (hx j))
    exact definable_binary_comp (f:=(· / ·)) F.ops.div (he u.2)
      (definable_binary_comp F.ops.add (A.definableFun_const _ (mem_univ _))
        (F.finsum Finset.univ he))
  obtain ⟨B,hB⟩ := (lifting_lemma F om hdense hdef p).exists
  have ht : Clock N (splitTime : SplitRow m n → ℕ) := hN ▸ split_clock m n
  obtain ⟨e,he⟩ := ht.first hk
  obtain ⟨u,hu,hu'⟩ := early_edits (Sum.inl 1 : SplitCol p) hm e he
  have hc' : EAC univ (updateMap L splitTime e (twoLayers p) (twoInput a B)) s :=
    hh splitTime e ht (by simp [SplitCol]; omega) (.inr he) _ _
  have h := (hu.asEAC univ).thenDo hc'
  rw [zero_add] at h
  apply hB s
  apply (h.view fun o : Ix n p => (⟨1,hL⟩,true,Sum.inr o.1,Sum.inr o.2)).congr
  intro x o
  simp only [updateMap,hu',states,projection,twoLayers,if_true,Matrix.mul_one]
  exact second_layer_identity a B x o.1 o.2

end MatrixComplexity.TransformerCacheUpdates
