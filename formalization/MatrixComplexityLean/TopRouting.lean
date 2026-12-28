import MatrixComplexityLean.TopWinner

/-! # A two-coordinate router with dummy labels and a one-group specialization -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

def Scheme (P : Data (Batch r c d) → Data Y) (Q : Data A → Data L)
    (admissible : (Batch r c d → Wire (A ⊕ L)) → Prop := fun _ => True) :=
  ∃ (w : Batch r c d → Wire (A ⊕ L)) (p : Data Y → Prop) (D : Set (Data (A ⊕ L))),
    admissible w ∧ IsOpen D ∧ 0 ∈ D ∧
    ∀ u z, Sum.elim u z ∈ D → (p (P (Wire.encode w u z)) ↔ ∀ j, Q u j ≤ z j)

def signId (t : Fin g) : ℝ := (t.val : ℝ) + 1

def routeScore (t v : Fin g) : ℝ := signId t * (8 * signId v) - 4 * signId v ^ 2

theorem route_upper (t : Fin g) : routeScore t t < 4 * (g : ℝ)^2 + 1 := by
  have h : signId t ≤ g := by unfold signId; exact_mod_cast t.isLt
  have h' : 0 ≤ signId t := by unfold signId; positivity
  unfold routeScore
  nlinarith

theorem route_positive (t : Fin g) : 0 < routeScore t t := by
  have h : 0 < signId t := by unfold signId; positivity
  unfold routeScore
  nlinarith

theorem route_unique {t v : Fin g} (h : v ≠ t) :
    routeScore t v < routeScore t t := by
  have h' : signId v ≠ signId t := by simpa [signId,Fin.val_inj] using h
  unfold routeScore
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h')]

def routeQ (q : Rows g m → F → Wire V) (i : Rows g m) : F ⊕ Bool → Wire V :=
  Sum.elim (q i) (fun a => .fixed (if a then signId i.1 else 1))

def routeC (w : Fin g × B → F → Wire V) : Label g B l → F ⊕ Bool → Wire V
  | .inl v => Sum.elim (fun _ => .fixed 0)
      (fun a => .fixed (if a then 8 * signId v else -(4 * signId v ^ 2)))
  | .inr (.inl j) => Sum.elim (w j)
      (fun a => .fixed (if a then 8 * signId j.1 else -(4 * signId j.1 ^ 2)))
  | .inr (.inr _) => Sum.elim (fun _ => .fixed 0)
      (fun a => .fixed (if a then 0 else 4 * (g : ℝ)^2 + 1))

theorem own_score (q : Rows g m → F → Wire V) (w : Fin g × B → F → Wire V)
    (t i v) (x : Data V) :
    duel (routeQ q (t,i)) (routeC (l := l) w (.inl v)) x = routeScore t v := by
  simp [duel,Fintype.sum_sum_type,Fintype.sum_bool,routeQ,routeC,Wire.read,routeScore,sub_eq_add_neg]

theorem other_score (q : Rows g m → F → Wire V) (w : Fin g × B → F → Wire V)
    (t i v j) (x : Data V) :
    duel (routeQ q (t,i)) (routeC (l := l) w (.inr (.inl (v,j)))) x =
    duel (q (t,i)) (w (v,j)) x + routeScore t v := by
  simp [duel,Fintype.sum_sum_type,Fintype.sum_bool,routeQ,routeC,Wire.read,routeScore,sub_eq_add_neg]

theorem high_score (q : Rows g m → F → Wire V) (w : Fin g × B → F → Wire V)
    (t i) (h : Fin l) (x : Data V) :
    duel (routeQ q (t,i)) (routeC w (.inr (.inr h))) x = 4 * (g : ℝ)^2 + 1 := by
  simp [duel,Fintype.sum_sum_type,Fintype.sum_bool,routeQ,routeC,Wire.read]

variable {P : Data (Batch r c d) → Data Y}

theorem routed (hp : Target P l rev) (Q : Data A → Data (Entries g m n))
    (q : Rows g m → F → Wire (A ⊕ Entries g m n))
    (w : Fin g × Fin n → F → Wire (A ⊕ Entries g m n))
    (hr : g * m ≤ r) (hc : g + (g * n + l) ≤ c) (hd : Fintype.card F + 2 ≤ d)
    (hz : ∀ t i v j, duel (q (t,i)) (w (v,j)) 0 = 0)
    (ht : ∀ t i j u z, duel (q (t,i)) (w (t,j)) (Sum.elim u z) = Q u (t,i,j) - z (t,i,j))
    {ok : (Batch r c d → Wire (A ⊕ Entries g m n)) → Prop}
    (hok : ∀ e a k, ok (flipWires rev (layout e a k (routeQ q) (routeC (l := l) w)))) :
    Scheme P Q ok := by
  obtain ⟨e,a,k,p,D,hD,h0,hs⟩ := winner hp (routeQ q) (routeC (l := l) w) hr
    (by simpa using hc) (by simpa using hd)
    (by intro t i x; rw [own_score]; exact (route_positive t).le)
    (by intros; rw [own_score,own_score]; exact route_unique ‹_›)
    (by intros; rw [other_score,own_score,hz,zero_add]; exact route_unique ‹_›)
    (by intros; rw [high_score,own_score]; exact route_upper _)
  refine ⟨_,p,D,hok e a k,hD,h0,?_⟩
  intro u z h
  rw [flip_encode]
  refine (hs _ h).trans ?_
  simp [other_score,own_score,ht,sub_nonpos,Entries]

theorem single (hp : Target P 0 rev) (Q : Data A → Data (Entries 1 m n))
    (q : Rows 1 m → F → Wire (A ⊕ Entries 1 m n))
    (w : Fin 1 × Fin n → F → Wire (A ⊕ Entries 1 m n))
    (hr : m ≤ r) (hc : 1 + n ≤ c) (hd : Fintype.card F ≤ d)
    (ht : ∀ t i j u z, duel (q (t,i)) (w (t,j)) (Sum.elim u z) = Q u (t,i,j) - z (t,i,j)) :
    Scheme P Q := by
  let a : Label 1 (Fin n) 0 → F → Wire (A ⊕ Entries 1 m n) :=
    Sum.elim (fun _ _ => .fixed 0) (Sum.elim w Fin.elim0)
  have ha (t i v x) : duel (q (t,i)) (a (.inl v)) x = 0 := by simp [a,duel,Wire.read]
  obtain ⟨e,h,k,p,D,hD,h0,hs⟩ := winner hp q a (by simpa using hr) (by simpa using hc) hd
    (by intros; rw [ha]) (fun _ _ _ he => (he (Subsingleton.elim ..)).elim)
    (fun _ _ _ _ he => (he (Subsingleton.elim ..)).elim) (fun _ _ i => Fin.elim0 i)
  refine ⟨flipWires rev (layout e h k q a),p,D,trivial,hD,h0,?_⟩
  intro u z hu
  rw [flip_encode]
  refine (hs _ hu).trans ?_
  simp only [ha]
  change (∀ t i j, duel (q (t,i)) (w (t,j)) (Sum.elim u z) ≤ 0) ↔ _
  simp [ht,sub_nonpos,Entries]

end MatrixComplexity.BatchedTop1
