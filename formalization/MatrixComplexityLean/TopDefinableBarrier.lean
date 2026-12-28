import MatrixComplexityLean.TopSheetMinimum
import MatrixComplexityLean.TameRelations

/-! # Definability of the strict region, barrier and local minimality -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

open FirstOrder Tame ReverseCompiler
open scoped ContDiff
variable {M : Language.{0,0}} [M.Structure ℝ] {Z : Type}


theorem safe_form (F : ExpField M) (P : ArithmeticPath X) (h : ∃ a, Safe P a)
    {x : Data Z → Data X} (hx : DefinableMap M univ x) :
    Form M fun z => Safe P (x z) := by
  obtain ⟨a,ha⟩ := h
  have hv := P.program.definable_eval_with_exp F.ops F.exp x hx
    (P.program.usesPrimitives_univ_of_standardRegularAt _ ha.1)
  have hr : Form M fun z => P.program.StandardRegularAt (x z) := by
    obtain ⟨src,he⟩ := exists_source_of_standardRegularAt P.program a ha.1
    rw [← he]
    exact source_regular F src hx
  have hs (t : PathTest P.registers) : Form M fun z =>
      t.sign.strictHolds (t.difference (P.program.eval (x z))) := by
    have hd := definable_binary_comp (f := (· - ·)) F.ops.sub (hv t.left) (hv t.right)
    have h0 := M.definableFun_const Z (mem_univ (0 : ℝ))
    cases t.sign
    · exact F.compare hd h0
    · exact Form.const _ _
    · exact F.compare h0 hd
  have ht := Form.all (fun i : Fin P.tests.length => hs (P.tests.get i))
  refine hr.and (ht.iff_of ?_)
  intro z
  exact ⟨fun h' t ht => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht; exact h' i,
    fun h' i => h' _ (List.get_mem _ _)⟩

theorem barrier_form (F : ExpField M) (P : ArithmeticPath X) (h : ∃ a, Safe P a)
    {x : Data Z → Data X} (hx : DefinableMap M univ x) :
    DefinableFun M univ fun z => barrier P (x z) := by
  obtain ⟨a,ha⟩ := h
  have hv := P.program.definable_eval_with_exp F.ops F.exp x hx
    (P.program.usesPrimitives_univ_of_standardRegularAt _ ha.1)
  have hd (u : Gap P.registers) : DefinableFun M univ
      (fun z => ((diff (P.program.eval (x z)) u)⁻¹)^2) := by
    have hr : DefinableFun M univ (fun z => u.2.elim 0 (P.program.eval (x z))) := by
      cases u.2
      · exact M.definableFun_const _ (mem_univ _)
      · exact hv _
    have h₁ := definable_binary_comp (f := (· / ·)) F.ops.div
      (M.definableFun_const Z (mem_univ 1))
      (definable_binary_comp (f := (· - ·)) F.ops.sub (hv u.1) hr)
    simpa only [diff,sq,one_div] using definable_binary_comp (f := (· * ·)) F.ops.mul h₁ h₁
  have hs (l : List (Gap P.registers)) : DefinableFun M univ (fun z =>
      (l.map fun u => ((diff (P.program.eval (x z)) u)⁻¹)^2).sum) := by
    induction l with
    | nil => exact M.definableFun_const _ (mem_univ _)
    | cons u l ih => exact definable_binary_comp F.ops.add (hd u) ih
  exact definable_binary_comp (f := (· / ·)) F.ops.div (hs _) (M.definableFun_const _ (mem_univ 2))

theorem close_form (F : ExpField M) {f g : Data Z → Data L} {r : Data Z → ℝ}
    (hf : DefinableMap M univ f) (hg : DefinableMap M univ g) (hr : DefinableFun M univ r) :
    Form M (fun q => dist (f q) (g q) ≤ r q) := by
  have h0 := Form.neg (F.compare hr (M.definableFun_const Z (mem_univ 0)))
  have h1 (j) := Form.neg (F.compare hr (definable_binary_comp (f := (· - ·)) F.ops.sub (hf j) (hg j)))
  have h2 (j) := Form.neg (F.compare hr (definable_binary_comp (f := (· - ·)) F.ops.sub (hg j) (hf j)))
  apply (h0.and (Form.all fun j => (h1 j).and (h2 j))).iff_of
  intro q
  simp only [not_lt]
  constructor
  · rintro ⟨h,hj⟩
    refine (dist_pi_le_iff h).mpr fun j => ?_
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hj j).1,(hj j).2]
  · intro h
    have hn := dist_nonneg.trans h
    refine ⟨hn,fun j => ?_⟩
    have hh := (dist_pi_le_iff hn).mp h j
    rw [Real.dist_eq,abs_le] at hh
    constructor <;> linarith [hh.1,hh.2]

theorem local_min_form [Fintype Z] (F : ExpField M)
    {f : Data Z → Data L → ℝ} {a : Data Z → Data L}
    (ha : DefinableMap M univ a)
    (hf : ∀ {R : Type} [Fintype R] {p : Data R → Data Z} {z : Data R → Data L},
      DefinableMap M univ p → DefinableMap M univ z →
      DefinableFun M univ fun y => f (p y) (z y)) :
    Form M (fun q => IsLocalMin (f q) (a q)) := by
  let H (q : Data Z) (r : Data Unit) :=
    0 < r () ∧ ∀ z, dist z (a q) ≤ r () → f q (a q) ≤ f q z
  have hd : Form M fun q => ∃ r, H q r := by
    apply Form.existsVec
    refine Form.and (F.compare (M.definableFun_const _ (mem_univ _)) (DefinableFun.proj M)) ?_
    apply Form.forallVec
    let p (x : Data ((Z ⊕ Unit) ⊕ L)) := x ∘ Sum.inl ∘ Sum.inl
    let z (x : Data ((Z ⊕ Unit) ⊕ L)) := x ∘ Sum.inr
    have hp : DefinableMap M univ p := fun _ => DefinableFun.proj M
    have hz : DefinableMap M univ z := fun _ => DefinableFun.proj M
    have hh : DefinableMap M univ (fun y => a (p y)) := fun i => (ha i).comp hp
    refine (close_form F hz hh (DefinableFun.proj M)).imp ?_
    exact (Form.neg (F.compare (hf hp hz) (hf hp hh))).iff_of (fun _ => not_lt)
  apply hd.iff_of
  intro q
  constructor
  · rintro ⟨r,hr,h⟩
    exact Filter.Eventually.mono (Metric.closedBall_mem_nhds (a q) hr) h
  · intro h
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨fun _ => r/2,half_pos hr,fun _ hz => hb (Metric.mem_ball.mpr
      (hz.trans_lt (half_lt_self hr)))⟩

end MatrixComplexity.BatchedTop1
