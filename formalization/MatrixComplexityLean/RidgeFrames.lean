import MatrixComplexityLean.RidgeDirections

/-! # Indexing the six directions by a matrix multiplication tensor -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

variable {r k : ℕ} [Algebra ℝ K] [Algebra ℂ K] (s : Env r k X K) (o : Fin r)

variable {m : ℕ}

abbrev IJ (m k : ℕ) := Fin m × Fin k

def target (m k : ℕ) : Cube (IJ m k) (IJ k m) (IJ m m) ℂ :=
  fun ⟨i,j,l⟩ => if i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2 then 1 else 0

def third (v : Fin m ↪ Fin r) (i : IJ m k) (j : IJ k m) (l : IJ m m) : Diff K :=
  if i.1 = l.1 ∧ i.2 = j.1 then motion s o (v l.2) (v j.2) else 0

def square (u v w : Fin k ↪ Fin r) : Frame (IJ k k) (IJ k k) (IJ k k) K where
  A i := rot s o true (u i.1) (w i.2)
  B j := rot s o true (w j.1) (v j.2)
  C l := rot s o false (u l.1) (v l.2)
  F _ _ := 0
  G i l := if i.1 = l.1 then rot s o false (w i.2) (v l.2) else 0
  H := third s o v

def rect (u v : Fin m ↪ Fin r) : Frame (IJ m k) (IJ k m) (IJ m m) K where
  A i := liftCol s o false (u i.1) i.2
  B j := liftCol s o true (v j.2) j.1
  C l := rot s o false (u l.1) (v l.2)
  F i j := if i.2 = j.1 then rot s o true (u i.1) (v j.2) else 0
  G _ _ := 0
  H := third s o v

theorem third_log (v : Fin m ↪ Fin r) (i : IJ m k) (j : IJ k m) (l : IJ m m) (x : K) (hx : x ≠ 0) :
    s.M.At (third s o v i j l x / x)
      (algebraMap ℂ K (target m k (i,j,l)) * s.V.wt (v l.2) x) := by
  by_cases h : i.1 = l.1 ∧ i.2 = j.1
  · rw [third,if_pos h]
    have hm := motion_log s o (v l.2) (v j.2) hx
    by_cases e : j.2 = l.2
    · simpa [target,h.1,h.2,e] using hm
    · simpa [target,h.1,h.2,e,v.injective.eq_iff,Ne.symm e] using hm
  · have hn : ¬(i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2) := fun hh => h ⟨hh.1,hh.2.1⟩
    simpa [third,h,target,hn] using s.M.zero

theorem square_leading {u v w : Fin k ↪ Fin r} (uw : ∀ i j, u i < w j)
    (wv : ∀ i j, w i < v j) :
    Leading s.M s.V (square s o u v w) (target k k) (fun l => v l.2) := by
  refine ⟨fun _ => rot_small _ _ _ (uw _ _),fun _ => rot_small _ _ _ (wv _ _),
    fun l => rot_small _ _ _ ((uw _ l.1).trans (wv _ _)),fun _ _ => s.M.small_zero,
    ?_,third_log s o v⟩
  intro i l
  simp only [square]
  split
  · exact rot_small _ _ _ (wv _ _)
  · exact s.M.small_zero

theorem rect_leading {u v : Fin m ↪ Fin r} (uv : ∀ i j, u i < v j) :
    Leading s.M s.V (rect s o u v) (target m k) (fun l => v l.2) := by
  refine ⟨fun _ => lift_small _ _ _ _ _,fun _ => lift_small _ _ _ _ _,
    fun l => rot_small _ _ _ (uv _ _),?_,fun _ _ => s.M.small_zero,third_log s o v⟩
  intro i j
  simp only [rect]
  split
  · exact rot_small _ _ _ (uv _ _)
  · exact s.M.small_zero

def Still (s : Env r k X K) (o : Fin r) (x : K) : Prop :=
  (∀ b i j, rot s o b i j x = 0) ∧ (∀ b i j, liftCol s o b i j x = 0) ∧ (∀ i, s.e i x = 0)

theorem Still.motion_eq {s : Env r k X K} {o : Fin r} {x : K} (h : Still s o x) (i j : Fin r) : motion s o i j x = 0 := by
  unfold motion; split_ifs <;> simp [h.1,h.2.2]

theorem Stillsq (u v w : Fin k ↪ Fin r) {x : K} (h : Still s o x) (hg : ∀ i, x ∈ s.V.reg i) :
    s.V.Frozen (square s o u v w) x := by
  refine ⟨hg,fun _ => h.1 _ _ _,fun _ => h.1 _ _ _,fun _ => h.1 _ _ _,fun _ _ => rfl,?_,?_⟩
  · intro i l; simp only [square]; split <;> simp [h.1]
  · intro i j l; simp only [square,third]; split <;> simp [h.motion_eq]

theorem Stillrect (u v : Fin m ↪ Fin r) {x : K} (h : Still s o x) (hg : ∀ i, x ∈ s.V.reg i) :
    s.V.Frozen (rect s o u v) x := by
  refine ⟨hg,fun _ => h.2.1 _ _ _,fun _ => h.2.1 _ _ _,fun _ => h.1 _ _ _,?_,fun _ _ => rfl,?_⟩
  · intro i l; simp only [rect]; split <;> simp [h.1]
  · intro i j l; simp only [rect,third]; split <;> simp [h.motion_eq]

theorem still_flat {x : K} (h : s.Flat x) : Still s o x :=
  ⟨fun _ _ _ => h.2 _,fun _ _ _ => h.2 _,fun _ => s.ec _ _ h.1⟩

theorem still_eta : Still s o s.η :=
  ⟨fun _ _ _ => s.dη _,fun _ _ _ => s.dη _,s.eη⟩

theorem still_noise (i : X) : Still s o (noise s i) := by
  refine ⟨?_,?_,fun _ => s.ec _ _ (s.cz _)⟩
  · simp [rot,noise,s.dz]
  · simp [liftCol,noise,s.dz]

end MatrixComplexity.RidgePrediction
