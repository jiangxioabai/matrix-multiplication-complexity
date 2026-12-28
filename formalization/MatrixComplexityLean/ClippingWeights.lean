import MatrixComplexityLean.ClippingTreeBlocks

/-! # Computing all clipping weights with three steps per example -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork ClippingDecisionTree

variable {m : ℕ}

theorem Block.weight : Block (fun (z : Data Unit) (_ : Unit) => clippingScale (z ())) 3 := by
  intro X Y R i G t hG n r
  let a := r (i ())
  let c : ClippingInstruction X n := .constant 1
  let g : ClippingInstruction X (n+1) := .sqrt a.succ
  let d : ClippingInstruction X (n+2) := .div (0 : Fin (n+1)).succ 0
  obtain ⟨S,hs,vs⟩ := hG (n+1) (fun u => (r u).succ) (fun _ => 0)
  obtain ⟨T,ht,vt⟩ := hG (n+3) (fun u => (r u).succ.succ.succ) (fun _ => 0)
  let runBranch : ClippingComparison → ClippingDecisionTree X Y (n+1) := fun
    | .positive => .step g (.step d T)
    | _ => S
  refine ⟨.step c (.compare a.succ 0 runBranch),?_,?_⟩
  · change 0 + (max (max S.maximumCost S.maximumCost) (1+(1+T.maximumCost)) + 1) ≤ 3+t
    omega
  intro x z
  rw [eval_step c _ _ _ trivial,eval_compare]
  let h : Data (Fin (n+1)) := Fin.cons 1 z
  change (runBranch (clipSign (h a.succ - h 0))).eval x h =
    some (G (z ∘ r) (fun _ => clippingScale (z a)))
  have hsign : clipSign (h a.succ-h 0) = clipSign (z a - 1) := by simp [h]
  rw [hsign]
  rcases le_or_gt (z a) 1 with hlo|hhi
  · have e : runBranch (clipSign (z a-1)) = S := by
      unfold clipSign
      split
      · rfl
      · rw [if_pos (by linarith : z a - 1 = 0)]
    have hw : Real.sqrt (z a) ≤ 1 := by simpa using Real.sqrt_le_sqrt hlo
    rw [e,vs]
    simp [h,Function.comp_def,clippingScale,max_eq_left hw]
  · have e : clipSign (z a-1) = .positive := by
      simp [clipSign,not_lt.mpr (sub_nonneg.mpr hhi.le),(sub_pos.mpr hhi).ne']
    have hp : 0 < z a := zero_lt_one.trans hhi
    have hw : 1 ≤ Real.sqrt (z a) := by simpa using Real.sqrt_le_sqrt hhi.le
    have hg : g.DefinedAt h := by
      change 0 ≤ h a.succ
      simpa [h] using hp.le
    have hv : g.value x h = Real.sqrt (z a) := by
      change Real.sqrt (h a.succ) = _
      simp [h]
    have hd : d.DefinedAt (Fin.cons (g.value x h) h) := by
      change g.value x h ≠ 0
      rw [hv]
      exact (Real.sqrt_pos.mpr hp).ne'
    have he : d.value x (Fin.cons (g.value x h) h) = 1 / Real.sqrt (z a) := by
      change (Fin.cons (g.value x h) h : Data (Fin (n+2))) (0 : Fin (n+1)).succ /
        g.value x h = _
      rw [Fin.cons_succ,hv]; rfl
    rw [e]
    change (step g (step d T)).eval x h = _
    rw [eval_step g _ x h hg,eval_step d _ _ _ hd,vt,he]
    simp [h,Function.comp_def,clippingScale,max_eq_right hw,one_div]

theorem Block.weights : Block (fun (z : Data (Fin m)) i => clippingScale (z i)) (3*m) := by
  induction m with
  | zero =>
    exact (Block.read (id : Fin 0 → Fin 0)).congr (fun _ i => Fin.elim0 i)
  | succ m ih =>
    have h := (Block.read (fun (_ : Unit) => (0 : Fin (m+1)))).thenDo Block.weight
    have t := (Block.read (Fin.succ (n := m))).thenDo ih
    have hc := (h.pair t).view (Fin.cases (motive := fun _ => Unit ⊕ Fin m) (.inl ()) Sum.inr)
    rw [zero_add,zero_add] at hc
    apply (hc.mono (show 3+3*m ≤ 3*(m+1) by omega)).congr
    intro z i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end MatrixComplexity.PerExampleGradientClipping
