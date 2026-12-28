import MatrixComplexityLean.MemoryAccess

/-! # Selecting a dyadic class with balanced degrees after tensoring -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Finset

variable {I K F : Type} [DecidableEq I] [DecidableEq K] [Fintype F]

def deg (a : F → I) (i : I) : ℕ := (Finset.univ.filter fun x => a x = i).card

theorem sum_deg [Fintype I] (a : F → I) : ∑ i, deg a i = Fintype.card F := by
  simpa [deg] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ a

theorem deg_sum (a : F → I) (i : I) :
    deg a i = ∑ x, if a x = i then 1 else 0 := by
  simp only [Finset.sum_boole,Nat.cast_id,deg]

theorem large_fiber [Fintype I] [Nonempty I] (a : F → I) :
    ∃ i, Fintype.card F ≤ Fintype.card I * deg a i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (deg a) Finset.univ_nonempty
  have h := Finset.sum_le_sum (s := Finset.univ) hi
  exact ⟨i,by simpa [sum_deg] using h⟩

theorem deg_le [Fintype K] (p : F → I × K) (hp : Function.Injective p) (i : I) :
    deg (fun x => (p x).1) i ≤ Fintype.card K := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun x => (p x).2) (fun _ _ => Finset.mem_univ _)
  intro x hx y hy h
  exact hp (Prod.ext (((Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2.symm) h)

theorem column_bound [Fintype I] (p : F → I × K) (hp : Function.Injective p)
    {v : ℕ} (hv : ∀ x, v ≤ deg (fun f => (p f).1) (p x).1) (j : K) :
    deg (fun f => (p f).2) j * v ≤ Fintype.card F := by
  classical
  let a := fun f => (p f).1
  let s := Finset.univ.filter fun f => (p f).2 = j
  have hin : Set.InjOn a s := by
    intro x hx y hy h
    exact hp (Prod.ext h (((Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2.symm))
  calc
    _ = ∑ _ ∈ s, v := by simp [deg,s]
    _ ≤ ∑ f ∈ s, deg a (a f) := Finset.sum_le_sum fun i _ => hv i
    _ = ∑ i ∈ s.image a, deg a i := (Finset.sum_image hin).symm
    _ ≤ ∑ i, deg a i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := sum_deg a

/-- Group a finite set by a statistic of the whole row. The chosen group
contains every member of each of its rows. -/
theorem bucket [Fintype I] [Fintype K] (p : F → I × K) (hp : Function.Injective p) :
    ∃ S : Finset F, Fintype.card F ≤ (1+Nat.log 2 (Fintype.card K))*S.card ∧
      ∀ i j, deg (fun x : ↥S => (p x.val).1) i * deg (fun x : ↥S => (p x.val).2) j ≤
        2*S.card := by
  let a := fun f => (p f).1
  let t : F → Fin (1+Nat.log 2 (Fintype.card K)) := fun f =>
    ⟨Nat.log 2 (deg a (a f)),by
      have hh := Nat.log_mono_right (b := 2) (deg_le p hp (a f))
      rw [add_comm]
      exact Nat.lt_succ_of_le hh⟩
  obtain ⟨l,hl⟩ := large_fiber t
  rw [Fintype.card_fin] at hl
  let S := Finset.univ.filter fun x => t x = l
  let u := fun x : ↥S => p x.val
  let b := fun x : ↥S => a x.val
  have he (x : ↥S) : deg b (b x) = deg a (b x) := by
    apply Finset.card_bij (fun y _ => y.val)
    · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro y hy
      have h : a y = a x.val := (Finset.mem_filter.mp hy).2
      have e : t y = t x.val := Fin.ext (by
        simp [t,h])
      have hs : y ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,e.trans (Finset.mem_filter.mp x.prop).2⟩
      exact ⟨⟨y,hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  let v := 2^l.val
  have bounds (x : ↥S) : v ≤ deg b (b x) ∧ deg b (b x) < 2*v := by
    have hpos : 0 < deg a (a x.val) :=
      Finset.card_pos.mpr ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have ht : Nat.log 2 (deg a (a x.val)) = l.val :=
      congrArg Fin.val (Finset.mem_filter.mp x.prop).2
    rw [he]
    unfold v
    rw [← ht]
    exact ⟨Nat.pow_log_le_self _ hpos.ne',by
      simpa only [pow_succ',b] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (deg a (a x.val))⟩
  refine ⟨S,hl,?_⟩
  intro i j
  have hcol := column_bound u (hp.comp Subtype.val_injective) (fun x => (bounds x).1) j
  rw [Fintype.card_coe] at hcol
  have hb : deg b i ≤ 2*v := by
    by_cases hz : deg b i = 0
    · omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    rw [← (Finset.mem_filter.mp hx).2]
    exact (bounds x).2.le
  exact (Nat.mul_le_mul_right _ hb).trans (by
    rw [Nat.mul_assoc,mul_comm v]
    exact Nat.mul_le_mul_left _ hcol)

theorem pair_deg (a : F → I) (b : F → K) (o : I × K) :
    deg (fun x : F × F => (a x.1,b x.2)) o = deg a o.1 * deg b o.2 := by
  rw [deg_sum,deg_sum,deg_sum,Fintype.sum_prod_type,Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [Prod.ext_iff,ite_and] <;> split_ifs <;> rfl

end MatrixComplexity.MemoryRecomputationAttention
