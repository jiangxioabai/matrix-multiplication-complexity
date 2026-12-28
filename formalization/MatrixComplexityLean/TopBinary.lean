import MatrixComplexityLean.TopScan

/-! # Binary search with branch-dependent continuations -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


def bits (n : ℕ) := Nat.clog 2 (n+1)
def fast (C n : ℕ) := C*(n+1)*(bits n+1)^4

theorem bits_le {n m : ℕ} (h : n ≤ m) : bits n ≤ bits m :=
  Nat.clog_mono_right _ (by omega)

theorem bits_cap (n : ℕ) : n < 2^bits n := Nat.le_pow_clog (by decide) _

theorem fast_le {n m : ℕ} (C : ℕ) (h : n ≤ m) : fast C n ≤ fast C m := by
  have := bits_le h
  unfold fast
  gcongr

variable {m s a c : ℕ} {b : Bool} {D : Set (Data X)} {F : Data X → Data Y}

theorem binary_search (f : Data X → ℕ) (hf : ∀ x ∈ D, f x ≤ m)
    (test : ∀ k, 0 < k → k ≤ m → ∃ v : Data X → Data Unit, DF v s ∧
      ∀ x ∈ D, v x () ≠ 0 ↔ k ≤ f x)
    (done : ∀ U ⊆ D, ∀ k ≤ m, (∀ x ∈ U, f x = k) → Algorithm b U F a c) :
    Algorithm b D F (bits m*s+a) (c+bits m) := by
  suffices go : ∀ n lo hi : ℕ, lo ≤ hi → hi ≤ m → hi < lo+2^n →
      ∀ U ⊆ D, (∀ x ∈ U, lo ≤ f x ∧ f x ≤ hi) → Algorithm b U F (n*s+a) (c+n) from
    go (bits m) 0 m (by omega) le_rfl (by simpa using bits_cap m) D Subset.rfl
      (fun x hx => ⟨Nat.zero_le _, hf x hx⟩)
  intro n
  induction n with
  | zero =>
    intro lo hi hl hh hn U hu hv
    simp only [pow_zero] at hn
    simpa using done U hu hi hh (fun x hx => by have := hv x hx; omega)
  | succ n ih =>
    intro lo hi hl hh hn U hu hv
    let k := lo+2^n
    have hk : lo < k := Nat.lt_add_of_pos_right (by positivity)
    by_cases h : hi < k
    · exact (ih lo hi hl hh h U hu hv).mono (by rw [Nat.succ_mul]; omega) (by omega)
    obtain ⟨v,dv,ev⟩ := test k (by omega) (by omega)
    rw [Nat.succ_mul, add_comm (n*s), add_assoc s, ← add_assoc c n, ← Fintype.card_unit]
    apply Algorithm.bank (df_stage dv)
    intro V hvu hs
    have vd := hvu.trans hu
    by_cases hv' : ∃ x ∈ V, k ≤ f x
    · obtain ⟨x,hx,hfx⟩ := hv'
      rw [pow_succ] at hn
      refine ih k hi (by omega) hh (by dsimp [k]; omega) V vd (fun y hy =>
        ⟨(ev y (vd hy)).mp ?_,(hv y (hvu hy)).2⟩)
      intro hz
      have he : sign (v x ()) = sign (v y ()) := congrFun (hs x hx y hy) ()
      have hnz := (ev x (vd hx)).mpr hfx
      rw [hz] at he
      unfold sign at he
      split_ifs at he <;> simp_all only [lt_irrefl, not_true_eq_false, ↓reduceIte] <;> contradiction
    · push Not at hv'
      exact ih lo (k-1) (by omega) (by omega) (by change k-1 < k; omega) V vd
        (fun y hy => ⟨(hv y (hvu hy)).1,by have := hv' y hy; omega⟩)

end MatrixComplexity.BatchedTop1
