import MatrixComplexityLean.TopGuards
import MatrixComplexityLean.TopCombinedPath

/-! # A regular straight-line implementation of the path barrier -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ReverseCompiler

variable {n : ℕ}

theorem compile_energy (c : Code A (Fin n)) (G : List (Gap n)) :
    ∃ d : Code A (Option (Fin n ⊕ Fin G.length)),
      d.nonlinearCount = c.nonlinearCount + G.length ∧
      (∀ x, d.value x none = 0 ∧ (∀ i, d.value x (some (.inl i)) = c.value x i) ∧
        ∀ i, d.value x (some (.inr i)) = (diff (c.value x) (G.get i))⁻¹) ∧
      ∀ x, c.RegularAt x → (∀ u ∈ G, diff (c.value x) u ≠ 0) → d.RegularAt x := by
  induction G with
  | nil =>
    let e : Option (Fin n ⊕ Fin ([] : List (Gap n)).length) → Option (Fin n) :=
      Option.map (Sum.elim id Fin.elim0)
    refine ⟨(c.constantWire 0).view e,rfl,?_,?_⟩
    · intro x
      exact ⟨by simp [e],fun i => by simp [e],fun i => Fin.elim0 i⟩
    · intro x h _; simpa using h
  | cons a G ih =>
    obtain ⟨d,hc,hv,hr⟩ := ih
    let z := Option.map (Sum.inl : Fin n → Fin n ⊕ Fin G.length) a.2
    let p := d.subWire (some (.inl a.1)) z
    let q := (p.constantWire 1).divWire none (some none)
    let old := fun (i : Option (Fin n ⊕ Fin G.length)) => some (some (some i))
    let h : Option (Fin n ⊕ Fin (a::G).length) →
        Option (Option (Option (Option (Fin n ⊕ Fin G.length)))) :=
      fun u => u.elim (old none) (Sum.elim (fun i => old (some (.inl i)))
        (Fin.cases none fun j => old (some (.inr j))))
    have he (x) : p.value x none = diff (c.value x) a := by
      have hz : d.value x z = a.2.elim 0 (c.value x) := by
        unfold z; cases a.2 <;> simp [(hv x).1,(hv x).2.1]
      rw [Code.value_subWire_new,hz,(hv x).2.1]; rfl
    refine ⟨q.view h,?_,?_,?_⟩
    · simp [p,q,Code.subWire,Code.constantWire,Code.divWire,Gate.nonlinearCost,hc,Nat.add_assoc]
    · intro x
      refine ⟨by simp [h,q,p,old,(hv x).1],fun i => by simp [h,q,p,old,(hv x).2.1],?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h,q,he]
      · simp [h,q,p,old,(hv x).2.2]
    · intro x hx hn
      rw [Code.regularAt_view,Code.regularAt_divWire,Code.regularAt_constantWire,
        Code.regularAt_subWire,Code.value_constantWire_old,he]
      exact ⟨hr x hx (fun _ hu => hn _ (List.mem_cons_of_mem a hu)),hn _ (by simp)⟩

/-- Affine encodings are signed wires followed by translations. -/
theorem shifted_code (w : X → Wire A) (s : Data X) :
    ∃ c : Code A X, c.nonlinearCount = 0 ∧ ∀ y, c.RegularAt y ∧
      c.value y = fun i => Wire.read y (w i) + s i := by
  obtain ⟨d,hd,he⟩ := signed_code (Sum.elim w (fun i => Wire.fixed (s i)))
  have hx (n : ℕ) (f : Fin n → X) :
      ∃ c : Code A ((X ⊕ X) ⊕ Fin n), c.nonlinearCount = 0 ∧ ∀ y, c.RegularAt y ∧
        (∀ i, c.value y (.inl i) = d.value y i) ∧
        ∀ i, c.value y (.inr i) = Wire.read y (w (f i)) + s (f i) := by
    induction n with
    | zero => exact ⟨d.view (Sum.elim id Fin.elim0),hd,
        fun y => ⟨(he y).1,fun _ => rfl,fun i => Fin.elim0 i⟩⟩
    | succ n ih =>
      obtain ⟨c,hc,hv⟩ := ih (f ∘ Fin.succ)
      let b := c.addWire (.inl (.inl (f 0))) (.inl (.inr (f 0)))
      let k := Sum.elim (fun i : X ⊕ X => some (Sum.inl i))
        (Fin.cases none (fun j : Fin n => some (.inr j)))
      refine ⟨b.view k,by simp [b,hc],fun y => ⟨by simp [b,(hv y).1],?_,?_⟩⟩
      · simp [b,k,(hv y).2.1]
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [b,k,(hv y).2.1,(he y).2,Wire.read]
        · simp [b,k,(hv y).2.2]
  let e := Fintype.equivFin X
  obtain ⟨c,hc,hv⟩ := hx _ e.symm
  exact ⟨c.view (Sum.inr ∘ e),hc,fun y => ⟨(hv y).1,
    funext fun i => by simpa using (hv y).2.2 (e i)⟩⟩

theorem compile_barrier (P : ArithmeticPath X) (w : X → Wire A) (s : Data X) :
    ∃ (n : ℕ) (Q : Program A n) (tests : List (Fin n × Fin n)),
      Q.nonlinearCount ≤ 2 * P.work ∧ ∀ y, let x := fun i => Wire.read y (w i) + s i
      (Safe P x → Q.StandardRegularAt y) ∧
      Q.equalityPotential tests y = barrier P x := by
  obtain ⟨c,hc,hv⟩ := shifted_code w s
  let e := (c.inlineProgram P.program).view Sum.inl
  let G := protectedGaps P
  obtain ⟨d,hd,he,hr⟩ := compile_energy e G
  let tests := List.ofFn (fun i => (d.port (some (.inr i)),d.port none))
  refine ⟨_,d.program,tests,?_,?_⟩
  · change d.nonlinearCount ≤ _
    rw [hd,Code.nonlinearCount_view,Code.inlineProgram_nonlinearCount,hc,zero_add]
    have h : G.length ≤ P.work := gaps_length P
    have hn : P.program.nonlinearCount ≤ P.work :=
      P.program.nonlinear_le_work.trans (Nat.le_add_right ..)
    omega
  intro y
  let x := fun i => Wire.read y (w i) + s i
  have hev : e.value y = P.program.eval x := by
    funext i
    simp [e,(hv y).2,x]
  constructor
  · intro h
    apply hr
    · rw [Code.regularAt_view,Code.inlineProgram_regularAt,(hv y).2]
      exact ⟨(hv y).1,h.1⟩
    · rw [hev]
      exact safe_ne _ _ h
  · have heq (i) : d.program.eval y (d.port (some (.inr i))) =
        (diff (P.program.eval x) (G.get i))⁻¹ := by
      rw [← hev]
      exact (he y).2.2 i
    have he0 : d.program.eval y (d.port none) = 0 := (he y).1
    simp only [Program.equalityPotential,tests,List.map_ofFn,Function.comp_def,heq,he0,sub_zero]
    unfold barrier energy
    rw [← List.ofFn_getElem_eq_map (protectedGaps P) (fun u => ((diff (P.program.eval x) u)⁻¹)^2)]
    rfl

end MatrixComplexity.BatchedTop1
