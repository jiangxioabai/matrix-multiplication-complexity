import MatrixComplexityLean.TopBinary

/-! # Toeplitz hashing by successive independent diagonals -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open Finset
abbrev Bit := ZMod 2
abbrev Bits (s : ℕ) := Fin s → Bit

variable {s t : ℕ}

def diagIndex (i : Fin t) (j : Fin s) : Fin (s+t) := ⟨i.val+j.val,by omega⟩

def toe (h : Bits (s+t)) (v : Bits s) : Bits t :=
  fun i => ∑ j, h (diagIndex i j) * v j

theorem toe_add (h g : Bits (s+t)) (v : Bits s) :
    toe (h+g) v = toe h v + toe g v := by
  funext i
  simp [toe,add_mul,sum_add_distrib]

theorem toe_sub (h : Bits (s+t)) (v w : Bits s) :
    toe h (v-w) = toe h v - toe h w := by
  funext i
  simp [toe,mul_sub,sum_sub_distrib]

theorem toe_onto {v : Bits s} (hv : v ≠ 0) (y : Bits t) :
    ∃ h : Bits (s+t), toe h v = y := by
  let M := Finset.univ.filter (fun j => v j ≠ 0)
  have hm : M.Nonempty := by
    by_contra he
    exact hv (funext fun j => by
      by_contra hn
      exact he ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  let m := M.max' hm
  have hn : v m ≠ 0 := (mem_filter.mp (M.max'_mem hm)).2
  have maxV (j : Fin s) (h : v j ≠ 0) : j ≤ m :=
    Finset.le_max' M j (mem_filter.mpr ⟨mem_univ _,h⟩)
  have pick (k : ℕ) (hk : k ≤ t) : ∃ h : Bits (s+t), ∀ i : Fin t, i.val < k → toe h v i = y i := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨h,hh⟩ := ih (by omega)
      let a : Fin t := ⟨k,hk⟩
      let g (i : Fin (s+t)) := if i = diagIndex a m then (y a-toe h v a)/v m else 0
      refine ⟨h+g,fun i hi => ?_⟩
      rw [toe_add,Pi.add_apply]
      rcases lt_or_eq_of_le (show i ≤ a by exact Nat.le_of_lt_succ hi) with hia|rfl
      · have he : toe g v i = 0 := by
          apply sum_eq_zero
          intro j _
          by_cases hj : v j = 0
          · rw [hj,mul_zero]
          have hne : diagIndex i j ≠ diagIndex a m := by
            have := maxV j hj
            simp only [diagIndex,ne_eq,Fin.mk.injEq]
            omega
          simp [g,hne]
        rw [he,add_zero,hh i hia]
      · unfold toe
        rw [sum_eq_single_of_mem (f := fun j => g (diagIndex a j) * v j) m (mem_univ _)]
        · change toe h v a + (if diagIndex a m = diagIndex a m then (y a-toe h v a)/v m else 0) * v m = _
          rw [if_pos rfl,div_mul_cancel₀ _ hn,add_sub_cancel]
        · intro j _ hj
          have hne : diagIndex a j ≠ diagIndex a m := by
            simp [diagIndex,Fin.val_inj,hj]
          simp [g,hne]
  obtain ⟨h,hh⟩ := pick t le_rfl
  exact ⟨h,funext fun i => hh i i.isLt⟩

theorem collision_count {v w : Bits s} (hne : v ≠ w) (t : ℕ) :
    (univ.filter (fun h : Bits (s+t) => (toe h v : Bits t) = toe h w)).card ≤ 2^s := by
  let K := univ.filter (fun h : Bits (s+t) => (toe h v : Bits t) = toe h w)
  choose g hg using fun y : Bits t => toe_onto (sub_ne_zero.mpr hne) y
  let f (p : K × Bits t) : Bits (s+t) := p.1.val + g p.2
  have hf (p : K × Bits t) : toe (f p) (v-w) = p.2 := by
    rw [show f p = p.1.val + g p.2 from rfl,toe_add,hg,toe_sub,(mem_filter.mp p.1.property).2,
      sub_self,zero_add]
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨u,l⟩ e
    have hb : b = l := (hf (a,b)).symm.trans (by rw [e,hf])
    subst l
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod,Fintype.card_coe,Bits,Fintype.card_fun,Bit,ZMod.card,
    Fintype.card_fin,pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem good_hash (S : Finset (Bits s)) (ht : S.card ^ 2 < 2^t) :
    ∃ h : Bits (s+t), InjOn (toe h : Bits s → Bits t) S := by
  let P := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let bad (p : Bits s × Bits s) := univ.filter
    (fun h : Bits (s+t) => (toe h p.1 : Bits t) = toe h p.2)
  have h1 : P.card < 2^t := (card_filter_le ..).trans_lt (by simpa [sq] using ht)
  have h2 : (P.biUnion bad).card < (univ : Finset (Bits (s+t))).card := by
    apply (card_biUnion_le_card_mul P bad (2^s)
      (fun p hp => collision_count (mem_filter.mp hp).2 t)).trans_lt
    simpa [Bits,Bit,Fintype.card_fun,ZMod.card,pow_add,mul_comm] using
      Nat.mul_lt_mul_of_pos_right h1 (show 0 < 2^s by positivity)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card h2
  refine ⟨a,fun v hv w hw e => ?_⟩
  by_contra hn
  exact ha (mem_biUnion.mpr ⟨(v,w),mem_filter.mpr
    ⟨mem_product.mpr ⟨hv,hw⟩,hn⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩)

end MatrixComplexity.BatchedTop1
