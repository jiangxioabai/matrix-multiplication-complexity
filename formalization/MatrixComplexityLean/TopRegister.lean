import MatrixComplexityLean.TopHankel
import MatrixComplexityLean.TranscendentalWork

/-! # Selecting by a nonzero difference without branching -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ReverseCompiler ArithmeticFormula ArithmeticInputCode

def bitValue (x : ℝ) := if 0 < x then (1:ℝ) else 0

theorem bit_circuit : EAC {x : Data Unit | x () ≠ 0}
    (fun x (_ : Unit) => bitValue (x ())) 7 := by
  let u := inputCode Unit
  let v := u.mulWire () ()
  let l := v.append (.unary Unary.log (v.port none))
  let t := (l.constantWire (1/2)).mulWire none (some none)
  let e := t.append (.unary Unary.exp (t.port none))
  let q := e.divWire (some (some (some (some (some ()))))) none
  let a := (q.constantWire 1).addWire (some none) none
  let o := (a.constantWire (1/2)).mulWire none (some none)
  refine ⟨o.view (fun _ => none),?_,by simp,?_⟩
  · simp [o,a,q,e,t,l,v,u,Code.mulWire,Code.divWire,Code.addWire,Code.constantWire,
      Gate.arithmeticCost]
  intro x hx
  have hx' : x () ≠ 0 := hx
  have hv : v.value x none = (x ()) ^ 2 := by simp [v,u,sq]
  have he : e.value x none = |x ()| := by
    change Real.exp (t.value x none) = _
    simp only [t,Code.value_mulWire_new,Code.value_constantWire_new,Code.value_constantWire_old,
      l,Code.value_append_new,Gate.runWith,Unary.log]
    change Real.exp (1 / 2 * Real.log (v.value x none)) = _
    rw [hv,← Real.sqrt_sq_eq_abs (x ())]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (sq_pos_of_ne_zero hx'), mul_comm]
  have hn : e.value x none ≠ 0 := he ▸ (abs_ne_zero.mpr hx')
  have hq : q.value x none = x () / |x ()| := by
    unfold q
    rw [Code.value_divWire_new, he]
    simp [e,t,l,v,u]
  constructor
  · rw [Code.regularAt_view]
    simp only [o,a,q,Code.regularAt_mulWire,Code.regularAt_addWire,Code.regularAt_constantWire,Code.regularAt_divWire]
    refine ⟨⟨?_,Or.inl rfl⟩,hn⟩
    change t.RegularAt x
    unfold t
    rw [Code.regularAt_mulWire,Code.regularAt_constantWire]
    refine ⟨?_,Or.inr ⟨rfl,by change 0 < v.value x none; rw [hv]; exact sq_pos_of_ne_zero hx'⟩⟩
    exact (Code.regularAt_mulWire ..).mpr
      (u.program.standardRegularAt_of_divisionFree inputCode_divisionFree x)
  · funext j
    simp only [o,a,Code.value_view,Code.value_mulWire_new,Code.value_addWire_new,
      Code.value_constantWire_new,Code.value_constantWire_old,hq]
    rcases hx'.lt_or_gt with h|h
    · simp [bitValue,h.not_gt,abs_of_neg h,div_neg,div_self hx']
    · simp [bitValue,h,abs_of_pos h,div_self hx']; norm_num

variable {f : Data I → Data A} {D : Set (Data I)} {s : ℕ}

/-- The repeated constant is the challenger's one-based numerical label. -/
theorem couple (hf : EAC D f s) (i j k : A) (l : ℝ)
    (hne : ∀ x ∈ D, f x i ≠ f x j) :
    EAC D (fun x b => if f x j < f x i then
        (if b then f x i else l) else (if b then f x j else f x k) : Data I → Data Bool)
        (s+14) := by
  let g (x : Data A) (_ : Unit) := x i - x j
  have h : DF g 1 := by simpa using! df_op .sub (fun _ : Unit => i) (fun _ => j)
  have h1 := hf.seqKeep ((h.asEAC _).compOn bit_circuit
    (U := {x : Data A | x i ≠ x j}) (fun x hx => sub_ne_zero.mpr hx)) (fun x hx => hne x hx)
  let p (b : Bool) : Formula (A ⊕ Unit) :=
    let v := Formula.read (.inl (if b then j else k))
    .binary .add v (.binary .mul (.read (.inr ()))
      (.binary .sub (if b then .read (.inl i) else .scalar l) v))
  have h2 := (df_formula p).asEAC univ
  apply (h1.thenDo h2).mono _ |>.congrOn
  · intro x hx b
    cases b <;> by_cases he : f x j < f x i <;>
      simp [p,Formula.value,Operation.value,bitValue,g,sub_pos,he]
  · simp [Fintype.sum_bool,p,Formula.operations]

end MatrixComplexity.BatchedTop1
