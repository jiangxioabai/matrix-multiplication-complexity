import MatrixComplexityLean.TrafficChain

/-! # The gradient of the sum of all outputs on an arbitrary open domain -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {Q : Task Y Z} {ρ : Data Y → Data X}
  {q : Task X O} {S R : State X O}
open ExactPolynomialAttention.JetCircuit (line line_zero line_continuous)

theorem spike_derivative (x : Data X) (i j : X) :
    HasDerivAt (fun t => line x (spike i) t j) (spike (coord i) (coord j)) 0 := by
  have hin : Function.Injective (coord (X:=X)) := by
    intro i j h
    by_contra hn
    have he : spike i i = spike i j := congrFun h (spike i)
    simp [spike,hn] at he
  have he : spike (coord i) (coord j) = spike i j := by simp [spike,hin.eq_iff]
  rw [he]
  simpa [line] using! (((hasDerivAt_id' (0:ℝ)).const_mul (spike i j)).const_add (x j))

def totalAt [Fintype O] (q : Task X O) (x : Data X) := ∑ i, q.result x i
def partials [Fintype O] (q : Task X O) (x : Data X) (i : X) :=
  deriv (fun t => totalAt q (line x (spike i) t)) 0

theorem reverse_job [Fintype O] [Fintype X] (hρ : MapsTo ρ Q.domain q.domain)
    (ho : IsOpen q.domain)
    (hm : 5*(2*q.mem)+7 ≤ Q.mem) (hp : 0 < q.mem) (h : ComputesIO q T) :
    ∃ g : Data Y → Data X, Job Q (inputSet ρ) (ports g) (20*(T+q.mem)) ∧
      ∀ z ∈ Q.domain, ∀ i, HasDerivAt
        (fun t => totalAt q (line (ρ z) (spike i) t)) (g z i) 0 := by
  obtain ⟨R,t,h,he,ht⟩ := h
  obtain ⟨p,hp',F,P,hf,hP,hs,hr⟩ := reverse_chain hρ hm hp h
  have ho' (i : O) : ∃ f ∈ R.slow, ∀ x ∈ q.domain, f x = q.result x i :=
    (h.sound (initial_sound _)).result i (by simp [he])
  choose y hy hy' using ho'
  let L : Test X Y := fun _ => ∑ i, LinearMap.proj (R:=ℝ) (φ:=fun _ : Scalar X => ℝ) (y i)
  have hw : Job Q (inputSet ρ ∪ P) (range (testAt (back F L))) (p*phaseBudget q.mem) := by
    intro S hS
    apply hr L
    refine (hS.lower subset_union_right).union ?_
    rintro _ ⟨f,rfl⟩
    exact Or.inr ⟨L 0 (spike f),rfl⟩
  let g := fun (z : Data Y) (i : X) => testAt (back F L) (coord i) z
  refine ⟨g,(hs.seq hw).relax Subset.rfl ?_ ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨coord i,rfl⟩
  · unfold phaseBudget
    nlinarith [show p ≤ p*q.mem from Nat.le_mul_of_pos_right _ hp]
  intro z hz i
  let u := line (ρ z) (spike i)
  have ha := hf z hz u (line_zero _ _) (spike (coord i)) (spike_derivative _ i)
  have hb := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _ => ha (y j) (Or.inr (hy j)))
  have hg : g z i = ∑ j, F z (spike (coord i)) (y j) := by
    simp [g,testAt,back,L,LinearMap.sum_apply]
  rw [hg]
  apply hb.congr_of_eventuallyEq
  have hu : Tendsto u (𝓝 0) (𝓝 (ρ z)) := by
    simpa [u] using (line_continuous (ρ z) (spike i)).continuousAt (x:=0) |>.tendsto
  filter_upwards [hu.eventually (ho.eventually_mem (hρ hz))] with t ht
  exact Finset.sum_congr rfl fun j _ => (hy' j _ ht).symm

theorem Job.finishOn [Fintype O] {g : Data X → Data O} (hg : EqOn g q.result q.domain)
    (hm : 0 < q.mem) (h : Job q (range coord) (ports g) t) :
    ComputesIO q (t+Fintype.card O*2) := by
  obtain ⟨S,k,hk,hr,ha⟩ := h _ ready_initial
  have he (D : Finset O) : ∃ R m, m ≤ D.card*2 ∧ Run q S R m ∧ ↑D ⊆ R.done := by
    induction D using Finset.induction_on with
    | empty => exact ⟨S,0,by simp,.nil,by simp⟩
    | @insert i D hi ih =>
      obtain ⟨R,m,hm',hw,hd⟩ := ih
      let f := fun x => g x i
      have hf : Small ({f} : Set (Scalar X)) 1 := ⟨{f},by simp,by simp⟩
      obtain ⟨W,l,hl,hy,hf'⟩ := loading R hf ((ha.extend hw).lower
        (singleton_subset_iff.mpr (mem_range_self i))) hm
      have hg : Move q W (W.write f {i}) 1 :=
        .store (by simp [hf']) ⟨{i},by simp,by simp⟩ (by rintro j rfl x hx;exact congrFun (hg hx) _)
      rw [Finset.card_insert_of_notMem hi,Finset.coe_insert]
      refine ⟨_,_,by omega,(hw.trans hy).snoc hg,?_⟩
      exact insert_subset (Or.inr rfl) ((hd.trans hy.retained.2).trans subset_union_left)
  obtain ⟨R,m,hm',hw,hd⟩ := he Finset.univ
  rw [Finset.coe_univ] at hd
  exact ⟨_,_,hr.trans hw,univ_subset_iff.mp hd,Nat.add_le_add hk hm'⟩


def gradientTask [Fintype O] (q : Task X O) (out : I → X) : Task X I :=
  ⟨24*q.mem,q.domain,fun x i => partials q x (out i)⟩

/-- Lemma 4.2. No bound on the number of local gates in a phase is required. -/
theorem reverse_sweep [Fintype O] [Fintype X] [Fintype I]
    (ho : IsOpen q.domain) (hp : 0 < q.mem) (h : ComputesIO q T) (out : I → X) :
    ComputesIO (gradientTask q out) (20*(T+q.mem)+Fintype.card I*2) := by
  obtain ⟨g,hg,he⟩ := reverse_job (q:=q) (Q:=gradientTask q out) (ρ:=id)
    (fun _ hx => hx) ho (by change _ ≤ 24*q.mem;omega) hp h
  apply Job.finishOn (g:=fun x i => g x (out i)) _ (by change 0 < 24*q.mem;omega)
  · apply hg.relax _ _ le_rfl
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact mem_range_self i
    · rintro _ ⟨i,rfl⟩;exact ⟨out i,rfl⟩
  · intro x hx
    exact funext fun i => (he x hx (out i)).deriv.symm

end MatrixComplexity.Communication
