import MatrixComplexityLean.ClippingTreeInputRestriction
import MatrixComplexityLean.ClippingNeutralRegion
import MatrixComplexityLean.CircuitWork

/-!
# Worst-case real tree costs for per-example clipping

Each operation must be defined along its executed path. We can truncate
a correct tree to any upper bound on the lengths of its executed paths
on a specified family. This justifies using the syntactic maximum even
in the lower bound restricted to strictly clipped inputs.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork Set
open scoped Matrix

variable {X Y Z : Type} {n s t : ℕ} {U V : Set (Data X)} {F : Data X → Data Y}

def clipSign (d : ℝ) : ClippingComparison :=
  if d < 0 then .negative else if d = 0 then .equal else .positive

namespace ClippingDecisionTree

def pathCost : {n : ℕ} → ClippingDecisionTree X Y n → Data X → Data (Fin n) → ℕ
  | _, .finish _, _, _ => 0
  | _, .step g next, z, h => g.cost + next.pathCost z (Fin.cons (g.value z h) h)
  | _, .compare a b next, z, h => (next (clipSign (h a - h b))).pathCost z h + 1

def halt : ClippingDecisionTree X Y n := .step (.constant 0) (.finish (fun _ => 0))

def limit : {n : ℕ} → ClippingDecisionTree X Y n → ℕ → ClippingDecisionTree X Y n
  | _, .finish out, _ => .finish out
  | _, .step g next, k => if g.cost ≤ k then .step g (next.limit (k-g.cost)) else halt
  | _, .compare a b next, k => if k = 0 then halt else
      .compare a b (fun u => (next u).limit (k-1))

theorem maximumCost_limit (T : ClippingDecisionTree X Y n) (k : ℕ) :
    (T.limit k).maximumCost ≤ k := by
  induction T generalizing k with
  | finish out => exact Nat.zero_le _
  | step g next ih =>
    rw [limit]
    split
    · rw [maximumCost]; have := ih (k-g.cost); omega
    · exact Nat.zero_le _
  | compare a b next ih =>
    rw [limit]
    split
    · exact Nat.zero_le _
    · rw [maximumCost]
      have := ih .negative (k-1)
      have := ih .positive (k-1)
      have := ih .equal (k-1)
      omega

theorem run_limit (T : ClippingDecisionTree X Y n) (k : ℕ) (z : Data X) (h : Data (Fin n))
    (hk : T.pathCost z h ≤ k) : (T.limit k).run z h = T.run z h := by
  induction T generalizing k with
  | finish out => rfl
  | step g next ih =>
    rw [pathCost] at hk
    rw [limit,if_pos (by omega),run,run,ih _ _ (show next.pathCost z (Fin.cons (g.value z h) h)
      ≤ k-g.cost by omega)]
  | compare a b next ih =>
    rw [pathCost] at hk
    rw [limit,if_neg (by omega),run,run]
    have H := ih (clipSign (h a-h b)) (k-1) h (by omega)
    exact congrArg (Option.map (fun r => (clipSign (h a-h b) :: r.1,r.2))) H

def view (ρ : Z → Y) : {n : ℕ} → ClippingDecisionTree X Y n → ClippingDecisionTree X Z n
  | _, .finish out => .finish (out ∘ ρ)
  | _, .step g next => .step g (next.view ρ)
  | _, .compare a b next => .compare a b (fun u => (next u).view ρ)

theorem maximumCost_view (T : ClippingDecisionTree X Y n) (ρ : Z → Y) :
    (T.view ρ).maximumCost = T.maximumCost := by
  induction T <;> simp_all [view,maximumCost]

theorem run_view (T : ClippingDecisionTree X Y n) (ρ : Z → Y) (z : Data X) (h : Data (Fin n)) :
    (T.view ρ).run z h = (T.run z h).map (fun r => (r.1,r.2 ∘ ρ)) := by
  induction T with
  | finish out => rfl
  | step g next ih =>
    rw [view,run,run,ih]
    split <;> rfl
  | compare a b next ih => simp [view,run,ih,Function.comp_def]

end ClippingDecisionTree

def Solves (U : Set (Data X)) (F : Data X → Data Y) (s : ℕ) : Prop :=
  ∃ T : ClippingDecisionTree X Y 0, T.maximumCost ≤ s ∧ ∀ z ∈ U, T.eval z Fin.elim0 = some (F z)

def treeCost (F : Data X → Data Y) := sInf {s | Solves univ F s}

theorem treeCost_le (h : Solves univ F s) : treeCost F ≤ s := csInf_le (OrderBot.bddBelow _) h

theorem Solves.attained (h : Solves univ F s) : Solves univ F (treeCost F) :=
  csInf_mem (s := {s | Solves univ F s}) ⟨s,h⟩

theorem Solves.of_path_cost (T : ClippingDecisionTree X Y 0)
    (hv : ∀ z ∈ U, T.eval z Fin.elim0 = some (F z))
    (hw : ∀ z ∈ U, T.pathCost z Fin.elim0 ≤ s) : Solves U F s := by
  refine ⟨_,T.maximumCost_limit s,?_⟩
  intro z hz
  rw [ClippingDecisionTree.eval,T.run_limit s z _ (hw z hz)]
  exact hv z hz

theorem Solves.mono (h : Solves U F s) (hw : s ≤ t) : Solves U F t := by
  obtain ⟨T,hs,hv⟩ := h
  exact ⟨T,hs.trans hw,hv⟩

theorem Solves.congr {G : Data X → Data Y} (h : Solves U F s)
    (he : ∀ z ∈ U, ∀ y, F z y = G z y) : Solves U G s := by
  obtain ⟨T,hs,hv⟩ := h
  exact ⟨T,hs,fun z hz => (hv _ hz).trans (congrArg some (funext (he z hz)))⟩

theorem Solves.restrict (h : Solves U F s) (hv : V ⊆ U) : Solves V F s := by
  obtain ⟨T,hs,he⟩ := h
  exact ⟨T,hs,fun z hz => he _ (hv hz)⟩

theorem Solves.view (h : Solves U F s) (ρ : Z → Y) : Solves U (fun z => F z ∘ ρ) s := by
  obtain ⟨T,hs,he⟩ := h
  refine ⟨T.view ρ,(T.maximumCost_view ρ).trans_le hs,?_⟩
  intro z hz
  rw [ClippingDecisionTree.eval,T.run_view]
  have := he z hz
  unfold ClippingDecisionTree.eval at this
  rw [Option.map_map]
  simpa only [Option.map_map,Option.map_some,Function.comp_def] using
    congrArg (Option.map (fun y => y ∘ ρ)) this

theorem Solves.chart {W : Set (Data Z)} (h : Solves U F s) (p : X → Z ⊕ ℝ)
    (hp : MapsTo (clippingInputAssembly p) W U) :
    Solves W (fun z => F (clippingInputAssembly p z)) s := by
  obtain ⟨T,hs,hv⟩ := h
  exact ⟨T.restrictInputs p,(T.maximumCost_restrictInputs p).trans_le hs,
    fun z hz => (T.eval_restrictInputs _ _ _).trans (hv _ (hp hz))⟩

abbrev Input (m T d : ℕ) := AggregateInput (Fin m) (Fin T) (Fin d) (Fin d)
abbrev Output (d : ℕ) := Fin d × Fin d

variable {m T d : ℕ}

def grad (z : Data (Input m T d)) (e : Fin m) :=
  (aggregateFeatures z e)ᵀ * aggregateBackprop z e

def plain (m T d : ℕ) (z : Data (Input m T d)) (p : Output d) :=
  ((stackedExamples (aggregateFeatures z))ᵀ * stackedExamples (aggregateBackprop z)) p.1 p.2

def full (m T d : ℕ) (z : Data (Input m T d)) (p : Output d) :=
  (∑ e, clippedMatrix (grad z e)) p.1 p.2

def first (m T d : ℕ) [NeZero d] (z : Data (Input m T d)) (_ : Unit) :=
  full m T d z (0,0)

def active (m T d : ℕ) : Set (Data (Input m T d)) := {z | ∀ e, 1 < frobeniusSq (grad z e)}

theorem Solves.first [NeZero d] (h : Solves univ (full m T d) s) :
    Solves univ (first m T d) s := h.view (fun _ => (0,0))

theorem neutral (m T d : ℕ) :
    ∃ V : Set (Data (Input m T d)), IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, full m T d z = plain m T d z := by
  obtain ⟨V,ho,hz,hv⟩ := exists_open_neutral_region (E := Fin m) (T := Fin T) (I := Fin d) (J := Fin d)
  exact ⟨V,ho,⟨_,hz⟩,fun z h => funext fun p => congrArg (fun A => A p.1 p.2) (hv z h)⟩

end MatrixComplexity.PerExampleGradientClipping
