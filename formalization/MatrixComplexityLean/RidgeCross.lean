import MatrixComplexityLean.RidgeDictionary

/-! # Product and logarithmic rules for noncommuting derivations -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K]


attribute [ext] Cross

namespace Cross

variable {S : Bank I J L K} {u v : Cross I J L K}

instance : Zero (Cross I J L K) := ⟨⟨0,0,0,0⟩⟩
instance : Add (Cross I J L K) := ⟨fun a b => ⟨a.ab + b.ab,a.ac + b.ac,a.bc + b.bc,a.abc + b.abc⟩⟩
instance : SMul K (Cross I J L K) :=
  ⟨fun a b => ⟨a • b.ab,a • b.ac,a • b.bc,a • b.abc⟩⟩

@[simp] theorem add_ab : (u+v).ab = u.ab + v.ab := rfl
@[simp] theorem smul_ab (a : K) : (a • u).ab = a • u.ab := rfl
@[simp] theorem zero_ab : (0 : Cross I J L K).ab = 0 := rfl
@[simp] theorem add_ac : (u+v).ac = u.ac + v.ac := rfl
@[simp] theorem smul_ac (a : K) : (a • u).ac = a • u.ac := rfl
@[simp] theorem zero_ac : (0 : Cross I J L K).ac = 0 := rfl
@[simp] theorem add_bc : (u+v).bc = u.bc + v.bc := rfl
@[simp] theorem smul_bc (a : K) : (a • u).bc = a • u.bc := rfl
@[simp] theorem zero_bc : (0 : Cross I J L K).bc = 0 := rfl
@[simp] theorem add_abc : (u+v).abc = u.abc + v.abc := rfl
@[simp] theorem smul_abc (a : K) : (a • u).abc = a • u.abc := rfl
@[simp] theorem zero_abc : (0 : Cross I J L K).abc = 0 := rfl

def pair (a b : Slope I J L K) : Cross I J L K :=
  ⟨fun i j => a.a i * b.b j,fun i l => a.a i * b.c l,fun j l => a.b j * b.c l,0⟩

def cubic (f : Cube I J L K) : Cross I J L K := ⟨0,0,0,f⟩

def join (z : Cross I J L K) (h : Slope I J L K) : Cross I J L K :=
  cubic (fun ⟨i,j,l⟩ => z.ab i j*h.c l + z.ac i l*h.b j + z.bc j l*h.a i)

theorem pair_mem {p q : Slope I J L K} (h : (p,q) ∈ S) : Paid S (pair p q) :=
  ⟨Bank.ab h,Bank.ac h,Bank.bc h,(Bank.space S).zero_mem⟩

theorem c_mem {f : Cube I J L K} (h : f ∈ Bank.space S) : Paid S (cubic f) := by
  constructor
  all_goals simp [cubic,h] <;> exact (Bank.space S).zero_mem

theorem zero_mem : Paid S 0 := c_mem ((Bank.space S).zero_mem)

end Cross

namespace Paid

open Cross

variable {S : Bank I J L K} {x y : Cross I J L K}

theorem add (hx : Paid S x) (hy : Paid S y) : Paid S (x+y) := by
  constructor
  · intro f
    convert (Bank.space S).add_mem (hx.ab f) (hy.ab f) using 1
    funext e
    exact add_mul _ _ _
  · intro f
    convert (Bank.space S).add_mem (hx.ac f) (hy.ac f) using 1
    funext e
    exact add_mul _ _ _
  · intro f
    convert (Bank.space S).add_mem (hx.bc f) (hy.bc f) using 1
    funext e
    exact add_mul _ _ _
  · exact (Bank.space S).add_mem hx.abc hy.abc

theorem scale (hx : Paid S x) (a : K) : Paid S (a • x) := by
  constructor
  · intro f
    convert (Bank.space S).smul_mem a (hx.ab f) using 1
    funext e
    exact mul_assoc _ _ _
  · intro f
    convert (Bank.space S).smul_mem a (hx.ac f) using 1
    funext e
    exact mul_assoc _ _ _
  · intro f
    convert (Bank.space S).smul_mem a (hx.bc f) using 1
    funext e
    exact mul_assoc _ _ _
  · exact (Bank.space S).smul_mem a hx.abc

theorem join (hx : Paid S x) (h : Slope I J L K) : Paid S (Cross.join x h) :=
  c_mem ((Bank.space S).add_mem ((Bank.space S).add_mem (hx.ab h.c) (hx.ac h.b)) (hx.bc h.a))

theorem unscale {a : K} (ha : a ≠ 0) (hx : Paid S (a • x)) : Paid S x := by
  convert hx.scale a⁻¹ using 1
  ext <;> simp [smul_eq_mul,←mul_assoc,ha]

theorem cancel (hx : Paid S (x + y)) (hy : Paid S y) : Paid S x := by
  convert hx.add (hy.scale (-1)) using 1
  ext <;> simp [smul_eq_mul] <;> ring

end Paid

abbrev Diff (K : Type) [Field K] [Algebra ℝ K] := Derivation ℝ K K

structure Frame (I J L K : Type) [Field K] [Algebra ℝ K] where
  A : I → Diff K
  B : J → Diff K
  C : L → Diff K
  F : I → J → Diff K
  G : I → L → Diff K
  H : I → J → L → Diff K

namespace Frame

variable [Algebra ℝ K] (D : Frame I J L K)

def slope (x : K) : Slope I J L K := ⟨fun i => D.A i x,fun j => D.B j x,fun l => D.C l x⟩

def cross (x : K) : Cross I J L K :=
  ⟨fun i j => D.A i (D.B j x) - D.F i j x,
   fun i l => D.A i (D.C l x) - D.G i l x,
   fun j l => D.B j (D.C l x),
   fun ⟨i,j,l⟩ => D.A i (D.B j (D.C l x)) - D.F i j (D.C l x) - D.G i l (D.B j x) + D.H i j l x⟩

def logCross (x : K) : Cross I J L K :=
  ⟨fun i j => D.A i (D.B j x / x) - D.F i j x / x,
   fun i l => D.A i (D.C l x / x) - D.G i l x / x,
   fun j l => D.B j (D.C l x / x),
   fun ⟨i,j,l⟩ => D.A i (D.B j (D.C l x / x)) - D.F i j (D.C l x / x) -
      D.G i l (D.B j x / x) + D.H i j l x / x⟩

theorem cross_add (x y : K) : D.cross (x+y) = D.cross x + D.cross y := by
  ext <;> simp [cross,smul_eq_mul] <;> ring

theorem cross_sub (x y : K) :
    D.cross (x-y) = D.cross x + (-1 : K) • D.cross y := by
  ext <;> simp [cross,smul_eq_mul] <;> ring

open Cross

theorem cross_mul (x y : K) :
    D.cross (x*y) = y • D.cross x +
      (x • D.cross y + pair (D.slope x) (D.slope y) + pair (D.slope y) (D.slope x) +
        join (D.cross x) (D.slope y) + join (D.cross y) (D.slope x)) := by
  ext <;> simp [cross,pair,join,cubic,slope,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul] <;> ring

theorem log_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.logCross (x*y) = D.logCross x + D.logCross y := by
  have h (d : Diff K) : d (x*y)/(x*y) = d x/x + d y/y := by
    rw [d.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp; ring
  ext <;> simp only [logCross,h,add_ab,add_ac,add_bc,add_abc,Pi.add_apply,map_add] <;> ring

set_option maxHeartbeats 1000000 in
theorem log_relation {x : K} (hx : x ≠ 0) :
    x • D.logCross x = D.cross x +
      ((-x⁻¹) • pair (D.slope x) (D.slope x) +
        (-x⁻¹) • join (D.cross x) (D.slope x) +
        (2*x⁻¹^2) • cubic (fun ⟨i,j,l⟩ => D.A i x * D.B j x * D.C l x)) := by
  ext <;> simp [cross,logCross,pair,join,cubic,slope,smul_eq_mul,
    div_eq_mul_inv,Derivation.leibniz_inv,Derivation.leibniz,
    smul_eq_mul] <;> field_simp <;> ring

end Frame

namespace Frame

open Cross

variable [Algebra ℝ K] (D : Frame I J L K)
  {S : Bank I J L K}

@[simp] theorem cross_zero : D.cross 0 = 0 := by ext <;> simp [cross]

@[simp] theorem log_one : D.logCross 1 = 0 := by ext <;> simp [logCross]

theorem log_inv {x : K} (hx : x ≠ 0) :
    D.logCross x⁻¹ = (-1 : K) • D.logCross x := by
  have h := D.log_mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx,D.log_one] at h
  have e {α : Type} (f g : α → K) (h : (0 : α → K) = f + g) :
      f = (-1 : K) • g := by
    simpa using eq_neg_of_add_eq_zero_left h.symm
  apply Cross.ext
  · simpa using eq_neg_of_add_eq_zero_left (congrArg Cross.ab h.symm : (D.logCross x⁻¹).ab + (D.logCross x).ab = 0)
  · simpa using eq_neg_of_add_eq_zero_left (congrArg Cross.ac h.symm : (D.logCross x⁻¹).ac + (D.logCross x).ac = 0)
  · simpa using eq_neg_of_add_eq_zero_left (congrArg Cross.bc h.symm : (D.logCross x⁻¹).bc + (D.logCross x).bc = 0)
  · exact e _ _ (congrArg Cross.abc h)

theorem log_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    D.logCross (x^n) = (n : K) • D.logCross x := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ,D.log_mul (pow_ne_zero n hx) hx,ih]
    ext <;> simp [add_mul]

theorem paid_log {x : K} (hx : x ≠ 0) (hp : (D.slope x,D.slope x) ∈ S) :
    Paid S (D.logCross x) ↔ Paid S (D.cross x) := by
  have hs := pair_mem hp
  have ht : Paid S (cubic (fun ⟨i,j,l⟩ => D.A i x * D.B j x * D.C l x)) :=
    c_mem (Bank.ab hp (D.slope x).c)
  let t := (-x⁻¹) • pair (D.slope x) (D.slope x) +
        (-x⁻¹) • join (D.cross x) (D.slope x) +
        (2*x⁻¹^2) • cubic (fun ⟨i,j,l⟩ => D.A i x * D.B j x * D.C l x)
  have hl : x • D.logCross x = D.cross x + t := D.log_relation hx
  have pt (h : Paid S (join (D.cross x) (D.slope x))) : Paid S t :=
    ((hs.scale _).add (h.scale _)).add (ht.scale _)
  constructor
  · intro h
    have hz := h.scale x
    rw [hl] at hz
    refine hz.cancel (pt ?_)
    convert ((hz.add (hs.scale x⁻¹)).join (D.slope x)) using 1
    ext <;> simp [t,join,cubic,pair] <;> ring
  · intro h
    apply Paid.unscale hx
    rw [hl]
    exact h.add (pt (h.join _))

end Frame

end MatrixComplexity.RidgePrediction
