import MatrixComplexityLean.TopModel

/-! # Reciprocal barriers for regular gate domains and strict comparisons -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {n : ℕ}

abbrev Gap (n : ℕ) := Fin n × Option (Fin n)
def diff (v : Data (Fin n)) (u : Gap n) := v u.1 - u.2.elim 0 v
def liftGap (u : Gap n) : Gap (n+1) := (u.1.succ,u.2.map Fin.succ)

open Classical in
def guardOf : Gate X n → List (Gap n)
  | .binary op _ j => if op = Binary.mul then [] else [(j,none)]
  | .unary op i => if op = Unary.exp then [] else [(i,none)]
  | _ => []

def guards : {n : ℕ} → Program X n → List (Gap n)
  | _, .empty => []
  | _, .push P g => (guards P ++ guardOf g).map liftGap

def strictChecks (l : List (PathTest n)) : List (Gap n) :=
  l.filterMap (fun t => match t.sign with
    | .zero => none
    | _ => some (t.left,some t.right))

def protectedGaps (P : ArithmeticPath X) := guards P.program ++ strictChecks P.tests

def Safe (P : ArithmeticPath X) (x : Data X) := P.program.StandardRegularAt x ∧
    ∀ t ∈ P.tests, t.sign.strictHolds (t.difference (P.program.eval x))

def energy (v : Data (Fin n)) (G : List (Gap n)) : ℝ :=
  (G.map (fun u => ((diff v u)⁻¹)^2)).sum / 2

def barrier (P : ArithmeticPath X) (x : Data X) :=
  energy (P.program.eval x) (protectedGaps P)

theorem lift_diff (P : Program X n) (g : Gate X n) (x : Data X) (u : Gap n) :
    diff ((P.push g).eval x) (liftGap u) = diff (P.eval x) u := by
  rcases u with ⟨i,_|j⟩ <;> simp [diff,liftGap,Program.eval,Program.runWith]

theorem gaps_length (P : ArithmeticPath X) :
    (protectedGaps P).length ≤ P.work := by
  have h {n} (Q : Program X n) : (guards Q).length ≤ Q.arithmeticCount := by
    induction Q with
    | empty => exact le_rfl
    | push Q g ih =>
      simp only [guards,List.length_map,List.length_append,Program.arithmeticCount]
      apply Nat.add_le_add ih
      cases g <;> simp [guardOf,Gate.arithmeticCost] <;> split <;> simp
  exact (List.length_append ..).le.trans
    (Nat.add_le_add (h P.program) (List.length_filterMap_le _ _))

theorem guard_ne (P : Program X n) (x : Data X) (h : P.StandardRegularAt x) :
    ∀ u ∈ guards P, diff (P.eval x) u ≠ 0 := by
  induction P with
  | empty => simp [guards]
  | push P g ih =>
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [lift_diff]
    rcases List.mem_append.mp hv with hv|hv
    · exact ih h.1 _ hv
    have hh := h.2
    cases g <;> simp [guardOf] at hv
    case binary op a b _ =>
      change op = Binary.mul ∨ (op = Binary.div ∧ P.eval x b ≠ 0) at hh
      have he := (hh.resolve_left hv.1).2
      simp [hv.2,diff,he]
    case unary op i _ =>
      change op = Unary.exp ∨ (op = Unary.log ∧ 0 < P.eval x i) at hh
      have he := (hh.resolve_left hv.1).2.ne'
      simp [hv.2,diff,he]

theorem safe_ne (P : ArithmeticPath X) (x : Data X) (hx : Safe P x) :
    ∀ u ∈ protectedGaps P, diff (P.program.eval x) u ≠ 0 := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · exact guard_ne _ _ hx.1 u h
  obtain ⟨⟨a,b,s⟩,ht,he⟩ := List.mem_filterMap.mp h
  have hsign := hx.2 _ ht
  cases s <;> simp [PathSign.strictHolds,PathTest.difference] at he hsign
  · subst u; exact sub_ne_zero.mpr hsign.ne
  · subst u; exact sub_ne_zero.mpr hsign.ne'

theorem energy_nonneg (v : Data (Fin n)) (G : List (Gap n)) : 0 ≤ energy v G := by
  unfold energy
  apply div_nonneg _ (by norm_num)
  refine List.sum_nonneg fun i hi => ?_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  exact sq_nonneg _

theorem single_gap (v : Data (Fin n)) (G : List (Gap n)) (u : Gap n) (hu : u ∈ G) :
    ((diff v u)⁻¹)^2 ≤ 2 * energy v G := by
  induction G with
  | nil => simp at hu
  | cons a G ih =>
    have he : energy v (a::G) = ((diff v a)⁻¹)^2 / 2 + energy v G := by
      simp [energy,add_div]
    rw [he]
    rcases List.mem_cons.mp hu with h | h
    · subst a; linarith [energy_nonneg v G]
    · linarith [ih h,sq_nonneg (diff v a)⁻¹]

theorem gap_cont (P : Program X n) {x : Data X} (h : P.StandardRegularAt x) (u : Gap n) :
    ContinuousAt (fun y => diff (P.eval y) u) x := by
  have hc (i) : ContinuousAt (fun y => P.eval y i) x :=
    (P.contDiffAt_eval (order := 1) x h i).continuousAt
  rcases u with ⟨i,_|j⟩
  · exact (hc i).sub continuousAt_const
  · exact (hc i).sub (hc j)

theorem barrier_cont (P : ArithmeticPath X) {x : Data X} (hx : Safe P x) :
    ContinuousAt (barrier P) x := by
  have h (G : List (Gap P.registers)) (hG : ∀ u ∈ G, u ∈ protectedGaps P) :
      ContinuousAt (fun y => (G.map (fun u => ((diff (P.program.eval y) u)⁻¹)^2)).sum) x := by
    induction G with
    | nil => exact continuousAt_const
    | cons u G ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (((gap_cont P.program hx.1 u).inv₀ (safe_ne P _ hx _ (hG _ (by simp)))).pow 2).add
        (ih (fun v hv => hG v (List.mem_cons_of_mem _ hv)))
  exact (h _ (fun _ h => h)).div_const 2

end MatrixComplexity.BatchedTop1
