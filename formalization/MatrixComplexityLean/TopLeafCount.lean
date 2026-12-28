import MatrixComplexityLean.TopScan
import MatrixComplexityLean.TopOpposite

/-! # Counting reachable ternary leaves and local isolation of numerical outputs -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {n c : ℕ}

theorem short_paths (T : ArithmeticDecisionTree X n) (P : Program X n) (ts : List (PathTest n))
    (c : ℕ) :
    ((T.paths P ts).filter (fun Q => decide (comparisons Q ≤ c))).length * 3^ts.length ≤ 3^c := by
  induction T with
  | reject => simp [ArithmeticDecisionTree.paths]
  | accept =>
    simp only [ArithmeticDecisionTree.paths,List.filter_cons,List.filter_nil,
      comparisons]
    split
    · simp only [List.length_cons,List.length_nil,zero_add,one_mul]
      exact Nat.pow_le_pow_right (by decide) (of_decide_eq_true (by assumption))
    · simp
  | step g T ih =>
    simpa only [ArithmeticDecisionTree.paths,List.length_map] using ih (P.push g) (ts.map PathTest.shift)
  | compare i j T U V a b d =>
    specialize a P (⟨i,j,.negative⟩::ts)
    specialize b P (⟨i,j,.zero⟩::ts)
    specialize d P (⟨i,j,.positive⟩::ts)
    simp only [ArithmeticDecisionTree.paths,List.filter_append,List.length_append,List.length_cons,
      pow_succ,← Nat.mul_assoc,add_mul] at a b d ⊢
    omega

variable {T : ArithmeticDecisionTree X 0} {F : Data X → Data Y}

theorem chain_lower [Fintype Y] (h : Solves T univ F) (hf : FiniteOutput F)
    (hc : Within T univ comparisons c) (m : ℕ) (D : ℕ → Set (Data X))
    (h0 : (D 0).Nonempty)
    (hd : ∀ k < m, D k ⊆ closure (D (k+1)))
    (he : ∀ i j, i < j → j ≤ m → ∀ x ∈ D i, ∀ y ∈ D j, F x ≠ F y) :
    m+1 ≤ 3^c := by
  classical
  let B := ((T.paths .empty []).filter (fun Q => decide (comparisons Q ≤ c))).toFinset
  have hb : B.card ≤ 3^c := (List.toFinset_card_le _).trans (by simpa using short_paths T .empty [] c)
  have go (k : ℕ) (hk : k ≤ m) :
      ∃ x ∈ D k, ∃ S ⊆ B, S.card = k ∧
        ∀ᶠ y in 𝓝 x, ∀ P ∈ S, P.realized y → ∃ i < k, ∃ z ∈ D i, F y = F z := by
    induction k with
    | zero =>
      obtain ⟨x,hx⟩ := h0
      exact ⟨x,hx,∅,Finset.empty_subset _,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨x,hx,S,hs,hcard,hnear⟩ := ih (by omega)
      obtain ⟨P,hp,hr⟩ := h.path (mem_univ x)
      have hpB : P ∈ B := List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hp,decide_eq_true (hc P hp x trivial hr)⟩)
      have hn : P ∉ S := by
        intro hin
        obtain ⟨i,hi,z,hz,he'⟩ := hnear.self_of_nhds P hin hr
        exact he i k hi (by omega) z hz x hx he'.symm
      have hu := hnear.and (h.near hf hp trivial hr)
      obtain ⟨y,hy,hg⟩ := mem_closure_iff_nhds.mp (hd k hk hx) _
        (eventually_eventually_nhds.mpr hu)
      refine ⟨y,hg,insert P S,Finset.insert_subset hpB hs,by rw [Finset.card_insert_of_notMem hn,
        hcard],?_⟩
      filter_upwards [hy] with z hv Q hq hr'
      rcases Finset.mem_insert.mp hq with rfl|hmem
      · exact ⟨k,by omega,x,hx,hv.2 trivial hr'⟩
      · obtain ⟨i,hi,w,hw,hew⟩ := hv.1 Q hmem hr'
        exact ⟨i,by omega,w,hw,hew⟩
  obtain ⟨x,hx,S,hs,hcard,hnear⟩ := go m le_rfl
  obtain ⟨P,hp,hr⟩ := h.path (mem_univ x)
  have hn : P ∉ S := by
    intro hin
    obtain ⟨i,hi,z,hz,he'⟩ := hnear.self_of_nhds P hin hr
    exact he i m hi le_rfl z hz x hx he'.symm
  have hpB : P ∈ B := List.mem_toFinset.mpr
    (List.mem_filter.mpr ⟨hp,decide_eq_true (hc P hp x trivial hr)⟩)
  have hc' := Finset.card_le_card (Finset.insert_subset hpB hs)
  rw [Finset.card_insert_of_notMem hn,hcard] at hc'
  exact hc'.trans hb

end MatrixComplexity.BatchedTop1
