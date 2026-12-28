import MatrixComplexityLean.TopOrder
import MatrixComplexityLean.TopProgramTests
import MatrixComplexityLean.WeightedProductWork

/-! # Scanning the matrix product with exactly one comparison per challenger -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {r c d n k : ℕ} {rat : Bool} {D : Set (Data (Batch r c d))}

def table (x : Data (Batch r c d)) (p : Fin r × Fin c) := similarity x p.1 p.2

theorem score_table (r c d : ℕ) : DF (table (r := r) (c := c) (d := d)) (rectWork r d c) := by
  let f : ProductIn (Fin r) (Fin d) (Fin c) → Batch r c d :=
    Sum.elim Sum.inl (fun j => .inr (j.2,j.1))
  exact ((read true univ f).thenDo ((rectWork_spec r d c).get (by simp) (by simp)
    (by simp))).mono (by omega)

theorem sign_leads (s : Data (Fin c)) (i j : Fin c) :
    leads s i j ↔ sign (s i - s j) = .gt ∨ sign (s i - s j) = .eq ∧ i ≤ j := by
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · simp [sign,leads,sub_neg.mpr h,h.not_ge]
  · simp [sign,leads,h]
  · simp [sign,leads,(sub_pos.mpr h).not_gt,(sub_pos.mpr h).ne',h.le,h.ne]

theorem lead_reflexive (s : Data (Fin c)) (i) : leads s i i := ⟨le_rfl,fun _ => le_rfl⟩

theorem scan_list [NeZero c] (P : Program (Batch r c d) n)
    (f : Fin r × Fin c → Fin n) (ts : List (PathTest n))
    (hf : ∀ x ∈ D, ∀ i, P.eval x (f i) = table x i)
    (L : List (Fin r × Fin c)) (g : Fin r → Fin c)
    (h : ∀ x ∈ D, ∀ i j, leads (similarity x i) (g i) j ∨ (i,j) ∈ L) :
    Leaves rat D predict P ts 0 L.length := by
  induction L generalizing D g ts with
  | nil =>
    apply Leaves.constant (fun i => index (g i))
    intro x hx
    funext i
    apply (predict_iff x _ _).mpr
    intro j
    exact (h x hx i j).resolve_right (by simp)
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    let diff (x : Data (Batch r c d)) := similarity x i (g i) - similarity x i j
    apply Leaves.ask (f (i,g i)) (f (i,j)) (f := diff)
      (fun x hx => by rw [hf x hx,hf x hx]; rfl)
    intro U hu hd l
    rcases U.eq_empty_or_nonempty with he|⟨x₀,h₀⟩
    · exact Leaves.constant 0 (by simp [he])
    have hw : ∃ a, ∀ x ∈ U, leads (similarity x i) a (g i) ∧ leads (similarity x i) a j := by
      have hh (x) (hx : x ∈ U) :
          leads (similarity x i) (g i) j ↔ leads (similarity x₀ i) (g i) j := by
        have he : sign (similarity x i (g i) - similarity x i j) =
            sign (similarity x₀ i (g i) - similarity x₀ i j) := hd x hx x₀ h₀
        rw [sign_leads,sign_leads,he]
      by_cases hm : leads (similarity x₀ i) (g i) j
      · exact ⟨g i,fun x hx => ⟨lead_reflexive _ _,(hh x hx).mpr hm⟩⟩
      · exact ⟨j,fun x hx => ⟨(leads_total _ _ _).resolve_left (mt (hh x hx).mp hm),
          lead_reflexive _ _⟩⟩
    obtain ⟨a,ha⟩ := hw
    refine ih l (fun x hx => hf x (hu hx)) (Function.update g i a) ?_
    intro x hx u v
    rcases h x (hu hx) u v with hv | hv
    · left
      by_cases hi : u = i
      · subst u; rw [Function.update_self]; exact leads_trans (ha _ hx).1 hv
      · rwa [Function.update_of_ne hi]
    · rcases List.mem_cons.mp hv with he | he
      · cases he; rw [Function.update_self]; exact Or.inl (ha _ hx).2
      · exact Or.inr he

theorem scan_upper (rat : Bool) (r c d : ℕ) [NeZero c] (D : Set (Data (Batch r c d))) :
    Algorithm rat D predict (rectWork r d c) (r*(c-1)) := by
  apply Algorithm.stage (s' := 0) (df_stage (score_table r c d))
  intro k P ts f hf
  let S := (Finset.univ : Finset (Fin r)) ×ˢ ((Finset.univ : Finset (Fin c)).erase 0)
  have he : S.toList.length = r*(c-1) := by
    simp [S,Finset.card_erase_of_mem]
  rw [← he]
  apply scan_list P f ts hf S.toList (fun _ => 0)
  intro x hx i j
  by_cases hj : j = 0
  · subst j; exact Or.inl (lead_reflexive _ _)
  · right; simp [S,hj]

theorem work_attained {X Y : Type} {U : Set (Data X)} {F : Data X → Data Y}
    {s a : ℕ} (h : Fits rat U F s a) : ∃ c, Fits rat U F (workMin rat U F) c :=
  Nat.sInf_mem (show {n : ℕ | ∃ c, Fits rat U F n c}.Nonempty from ⟨s,a,h⟩)

theorem compare_attained {X Y : Type} {U : Set (Data X)} {F : Data X → Data Y}
    {s a : ℕ} (h : Fits rat U F s a) : ∃ t, Fits rat U F t (compareMin rat U F) :=
  Nat.sInf_mem (show {n : ℕ | ∃ s, Fits rat U F s n}.Nonempty from ⟨a,s,h⟩)

theorem Fits.work_le {X Y : Type} {U : Set (Data X)} {F : Data X → Data Y}
    {s a : ℕ} (h : Fits rat U F s a) : workMin rat U F ≤ s :=
  Nat.sInf_le (show s ∈ {n : ℕ | ∃ c, Fits rat U F n c} from ⟨a,h⟩)

theorem Fits.compare_le {X Y : Type} {U : Set (Data X)} {F : Data X → Data Y}
    {s a : ℕ} (h : Fits rat U F s a) : compareMin rat U F ≤ a :=
  Nat.sInf_le (show a ∈ {n : ℕ | ∃ s, Fits rat U F s n} from ⟨s,h⟩)

end MatrixComplexity.BatchedTop1
