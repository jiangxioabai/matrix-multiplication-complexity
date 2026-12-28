import MatrixComplexityLean.RidgeCross

/-! # Detecting negative support through paid logarithmic derivatives -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {P : Type} [Algebra ℝ K]

/-- Nonnegative support in one coordinate of an ordered series field, and
the corresponding half-exponent of the first monomial. -/
structure Filtered (P K : Type) [Field K] [Algebra ℝ K] where
  reg : P → Subring K
  wt : P → K → ℚ
  mul : ∀ p {x y}, x ≠ 0 → y ≠ 0 → wt p (x*y) = wt p x + wt p y
  inv : ∀ p {x}, x ≠ 0 → x ∈ reg p → wt p x = 0 → x⁻¹ ∈ reg p
  root : ∀ p {x : K} {n : ℕ}, 0 < n → x^n ∈ reg p → wt p (x^n) = 0 → x ∈ reg p
  real : ∀ p a, algebraMap ℝ K a ∈ reg p
  real_wt : ∀ p a, wt p (algebraMap ℝ K a) = 0

namespace Filtered

variable {V : Filtered P K} {D : Frame I J L K} {S T : Bank I J L K} {x y : K}

def Seen (V : Filtered P K) (D : Frame I J L K) (S : Bank I J L K) (p : P) : Prop :=
  ∃ x : K, x ≠ 0 ∧ Paid S (D.logCross x) ∧ V.wt p x ≠ 0

theorem Seen.mono {p : P} (h : V.Seen D S p) (he : S ⊆ T) : V.Seen D T p := by
  obtain ⟨x,hx,hp,hw⟩ := h
  exact ⟨_,hx,hp.mono he,hw⟩

structure Ready (V : Filtered P K) (D : Frame I J L K) (S : Bank I J L K) (x : K) : Prop where
  paid : Paid S (D.cross x)
  good : ∀ p, ¬V.Seen D S p → x ∈ V.reg p

structure Logged (V : Filtered P K) (D : Frame I J L K) (S : Bank I J L K) (x : K) : Prop where
  ne : x ≠ 0
  paid : Paid S (D.logCross x)
  good : ∀ p, ¬V.Seen D S p → x ∈ V.reg p

theorem Ready.mono (h : V.Ready D S x) (he : S ⊆ T) : V.Ready D T x :=
  ⟨h.paid.mono he,fun p hp => h.good p (fun h => hp (h.mono he))⟩

theorem Logged.mono (h : V.Logged D S x) (he : S ⊆ T) : V.Logged D T x :=
  ⟨h.ne,h.paid.mono he,fun p hp => h.good p (fun h => hp (h.mono he))⟩

theorem Logged.null (h : V.Logged D S x) (p : P) (hp : ¬V.Seen D S p) : V.wt p x = 0 :=
  Classical.byContradiction fun hn => hp ⟨_,h.ne,h.paid,hn⟩

theorem Ready.log (h : V.Ready D S x) (hx : x ≠ 0) (he : (D.slope x,D.slope x) ∈ S) :
    V.Logged D S x := ⟨hx,(D.paid_log hx he).mpr h.paid,h.good⟩

theorem Logged.ready (h : V.Logged D S x) (he : (D.slope x,D.slope x) ∈ S) :
    V.Ready D S x := ⟨(D.paid_log h.ne he).mp h.paid,h.good⟩

theorem Logged.mul (h : V.Logged D S x) (g : V.Logged D S y) : V.Logged D S (x*y) := by
  refine ⟨mul_ne_zero h.ne g.ne,?_,fun p hp => (V.reg p).mul_mem (h.good p hp) (g.good p hp)⟩
  rw [D.log_mul h.ne g.ne]
  exact h.paid.add g.paid

theorem Logged.inv (h : V.Logged D S x) : V.Logged D S x⁻¹ := by
  refine ⟨inv_ne_zero h.ne,?_,fun p hp => V.inv p h.ne (h.good p hp) (h.null p hp)⟩
  rw [D.log_inv h.ne]
  exact h.paid.scale _

theorem Logged.root [CharZero K] {n : ℕ} (h : V.Logged D S (x^n)) (hn : 0 < n) :
    V.Logged D S x := by
  have hx : x ≠ 0 := fun h0 => h.ne (by rw [h0,zero_pow hn.ne'])
  refine ⟨hx,?_,fun p hp => V.root p hn (h.good p hp) (h.null p hp)⟩
  have t := h.paid
  rw [D.log_pow hx] at t
  exact Paid.unscale (Nat.cast_ne_zero.mpr hn.ne') t

theorem Ready.add (h : V.Ready D S x) (g : V.Ready D S y) : V.Ready D S (x+y) := by
  refine ⟨?_,fun p hp => (V.reg p).add_mem (h.good p hp) (g.good p hp)⟩
  rw [D.cross_add]; exact h.paid.add g.paid

theorem Ready.sub (h : V.Ready D S x) (g : V.Ready D S y) : V.Ready D S (x-y) := by
  refine ⟨?_,fun p hp => (V.reg p).sub_mem (h.good p hp) (g.good p hp)⟩
  rw [D.cross_sub]; exact h.paid.add (g.paid.scale _)

theorem Ready.mul (h : V.Ready D S x) (g : V.Ready D S y)
    (hp : (D.slope x,D.slope y) ∈ S) (hq : (D.slope y,D.slope x) ∈ S) :
    V.Ready D S (x*y) := by
  refine ⟨?_,fun p hp => (V.reg p).mul_mem (h.good p hp) (g.good p hp)⟩
  rw [D.cross_mul]
  exact (h.paid.scale _).add (((((g.paid.scale _).add (Cross.pair_mem hp)).add
    (Cross.pair_mem hq)).add (h.paid.join _)).add (g.paid.join _))

theorem Ready.smul (h : V.Ready D S x) (a : ℝ) : V.Ready D S (algebraMap ℝ K a*x) := by
  refine ⟨?_,fun p hp => (V.reg p).mul_mem (V.real p a) (h.good p hp)⟩
  convert h.paid.scale (algebraMap ℝ K a) using 1
  ext <;> simp [Frame.cross,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul] <;> ring

def Plain (V : Filtered P K) (D : Frame I J L K) (x : K) : Prop :=
  D.cross x = 0 ∧ ∀ p, x ∈ V.reg p

theorem Plain.ready (h : V.Plain D x) : V.Ready D S x :=
  ⟨by rw [h.1]; exact Cross.zero_mem, fun p _ => h.2 p⟩

structure Frozen (V : Filtered P K) (D : Frame I J L K) (x : K) : Prop where
  good : ∀ p, x ∈ V.reg p
  a : ∀ i, D.A i x = 0
  b : ∀ j, D.B j x = 0
  c : ∀ l, D.C l x = 0
  f : ∀ i j, D.F i j x = 0
  g : ∀ i l, D.G i l x = 0
  h : ∀ i j l, D.H i j l x = 0

theorem frozen_real (V : Filtered P K) (D : Frame I J L K) (a : ℝ) :
    V.Frozen D (algebraMap ℝ K a) := by
  constructor <;> simp [V.real,Derivation.map_algebraMap]

theorem Frozen.plain (h : V.Frozen D x) : V.Plain D x :=
  ⟨by ext <;> simp [Frame.cross,h.a,h.b,h.c,h.f,h.g,h.h],h.good⟩

theorem Frozen.logged (h : V.Frozen D x) (hx : x ≠ 0) : V.Logged D S x := by
  refine ⟨hx,?_,fun p _ => h.good p⟩
  have hz : D.logCross x = 0 := by ext <;> simp [Frame.logCross,h.a,h.b,h.c,h.f,h.g,h.h]
  rw [hz]; exact Cross.zero_mem

end Filtered

end MatrixComplexity.RidgePrediction
