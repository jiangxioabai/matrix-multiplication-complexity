import MatrixComplexityLean.AlgebraicBorderRank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Accounting for the mixed derivatives of a scalar program

A binary gate contributes one product for each row of its 2-by-2 matrix
of second partial derivatives. A unary gate contributes one product.
All gates and all outputs use the same finite bank of products.
-/

noncomputable section

open scoped BigOperators Topology
open Filter
open MatrixComplexity.BilinearAlgorithms

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

/-- Values assigned to a unary operation and its first two derivatives. -/
structure Unary where
  value : ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ

/-- Values assigned to a binary operation, its first partial derivatives
and the two rows of the derivative of its first partials. -/
structure Binary where
  value : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dxy : ℝ → ℝ → ℝ
  dyx : ℝ → ℝ → ℝ
  dyy : ℝ → ℝ → ℝ

def Unary.exp : Unary := ⟨Real.exp, Real.exp, Real.exp⟩

def Unary.log : Unary := ⟨Real.log, fun x => x⁻¹, fun x => -(x ^ 2)⁻¹⟩

def Binary.mul : Binary :=
  ⟨(· * ·), fun _ y => y, fun x _ => x, fun _ _ => 0, fun _ _ => 1,
    fun _ _ => 1, fun _ _ => 0⟩

def Binary.div : Binary :=
  ⟨(· / ·), fun _ y => y⁻¹, fun x y => -x / y ^ 2, fun _ _ => 0,
    fun _ y => -(y ^ 2)⁻¹, fun _ y => -(y ^ 2)⁻¹, fun x y => 2 * x / y ^ 3⟩

/-- Scalar straight-line instructions refer to earlier instructions. -/
inductive Gate (X : Type*) (n : ℕ)
  | constant (c : ℝ)
  | input (x : X)
  | add (a b : Fin n)
  | sub (a b : Fin n)
  | unary (op : Unary) (a : Fin n)
  | binary (op : Binary) (a b : Fin n)

inductive Program (X : Type*) : ℕ → Type _
  | empty : Program X 0
  | push {n : ℕ} (prev : Program X n) (gate : Gate X n) : Program X (n + 1)

variable {X I J L V : Type*}

def Gate.runWith {n : ℕ} (c : ℝ → V) (inp : X → V)
    (add sub : V → V → V) (unary : Unary → V → V) (binary : Binary → V → V → V)
    (prev : Fin n → V) : Gate X n → V
  | .constant a => c a
  | .input x => inp x
  | .add a b => add (prev a) (prev b)
  | .sub a b => sub (prev a) (prev b)
  | .unary op a => unary op (prev a)
  | .binary op a b => binary op (prev a) (prev b)

def Program.runWith (c : ℝ → V) (inp : X → V)
    (add sub : V → V → V) (unary : Unary → V → V) (binary : Binary → V → V → V)
    {n : ℕ} : Program X n → Fin n → V
  | .empty => Fin.elim0
  | .push prev gate =>
    let values := prev.runWith c inp add sub unary binary
    Fin.cons (gate.runWith c inp add sub unary binary values) values

def Gate.rankCost {n : ℕ} : Gate X n → ℕ
  | .unary .. => 1
  | .binary .. => 2
  | _ => 0

def Gate.nonlinearCost {n : ℕ} : Gate X n → ℕ
  | .unary .. | .binary .. => 1
  | _ => 0

def Program.rankBudget {n : ℕ} : Program X n → ℕ
  | .empty => 0
  | .push prev gate => prev.rankBudget + gate.rankCost

def Program.nonlinearCount {n : ℕ} : Program X n → ℕ
  | .empty => 0
  | .push prev gate => prev.nonlinearCount + gate.nonlinearCost

theorem Program.rankBudget_le_twice_nonlinearCount {n : ℕ} (P : Program X n) :
    P.rankBudget ≤ 2 * P.nonlinearCount := by
  induction P with
  | empty => exact Nat.le_refl 0
  | push prev gate ih =>
    cases gate <;> simp only [Program.rankBudget, Program.nonlinearCount,
      Gate.rankCost, Gate.nonlinearCost] <;> omega

/-- Constant, directional, and mixed coefficients. Directions can be the
columns of any two fixed linear maps into the program's input space. -/
structure Jet (I J : Type*) where
  value : ℝ
  left : I → ℝ
  right : J → ℝ
  mixed : I → J → ℝ

def Jet.constant (x : ℝ) : Jet I J := ⟨x, 0, 0, 0⟩

def Jet.input (x : ℝ) (l : I → ℝ) (r : J → ℝ) : Jet I J := ⟨x, l, r, 0⟩

def Jet.add (a b : Jet I J) : Jet I J :=
  ⟨a.value + b.value, a.left + b.left, a.right + b.right, a.mixed + b.mixed⟩

def Jet.sub (a b : Jet I J) : Jet I J :=
  ⟨a.value - b.value, a.left - b.left, a.right - b.right, a.mixed - b.mixed⟩

def product (a : I → ℝ) (b : J → ℝ) : I → J → ℝ := fun i j => a i * b j

def Jet.unary (op : Unary) (a : Jet I J) : Jet I J :=
  let d := op.first a.value
  ⟨op.value a.value, d • a.left, d • a.right,
    d • a.mixed + product a.left (op.second a.value • a.right)⟩

def Jet.binaryRowLeft (op : Binary) (a b : Jet I J) : J → ℝ :=
  op.dxx a.value b.value • a.right + op.dxy a.value b.value • b.right

def Jet.binaryRowRight (op : Binary) (a b : Jet I J) : J → ℝ :=
  op.dyx a.value b.value • a.right + op.dyy a.value b.value • b.right

def Jet.binary (op : Binary) (a b : Jet I J) : Jet I J :=
  let dx := op.dx a.value b.value
  let dy := op.dy a.value b.value
  ⟨op.value a.value b.value, dx • a.left + dy • b.left, dx • a.right + dy • b.right,
    (dx • a.mixed + dy • b.mixed) +
      (product a.left (binaryRowLeft op a b) + product b.left (binaryRowRight op a b))⟩

def Program.evalJet {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) : Fin n → Jet I J :=
  P.runWith Jet.constant (fun x => Jet.input (base x) (l x) (r x))
    Jet.add Jet.sub Jet.unary Jet.binary

def Program.eval {n : ℕ} (P : Program X n) (inp : X → ℝ) : Fin n → ℝ :=
  P.runWith id inp (· + ·) (· - ·) Unary.value Binary.value

private abbrev Factors (I J : Type*) := (I → ℝ) × (J → ℝ)

private def span (S : Finset (Factors I J)) : Submodule ℝ (I → J → ℝ) :=
  Submodule.span ℝ ((fun x : Factors I J => product x.1 x.2) '' (S : Set _))

private theorem span_mono {S T : Finset (Factors I J)} (h : S ⊆ T) : span S ≤ span T :=
  Submodule.span_mono (Set.image_mono h)

private theorem product_mem_span {S : Finset (Factors I J)} {x : Factors I J}
    (hx : x ∈ S) : product x.1 x.2 ∈ span S :=
  Submodule.subset_span (Set.mem_image_of_mem _ hx)

private theorem exists_common_factors {n : ℕ} (P : Program X n) (base : X → ℝ)
    (l : X → I → ℝ) (r : X → J → ℝ) :
    ∃ S : Finset (Factors I J), S.card ≤ P.rankBudget ∧
      ∀ g, (P.evalJet base l r g).mixed ∈ span S := by
  classical
  induction P with
  | empty => exact ⟨∅, by simp [Program.rankBudget], fun g => Fin.elim0 g⟩
  | push prev gate ih =>
    obtain ⟨S, hcard, hprev⟩ := ih
    have keep {gate : Gate X _} {T : Finset (Factors I J)}
        (hST : S ⊆ T) (hT : T.card ≤ (Program.push prev gate).rankBudget)
        (hnew : ((Program.push prev gate).evalJet base l r 0).mixed ∈ span T) :
        ∃ U : Finset (Factors I J), U.card ≤ (Program.push prev gate).rankBudget ∧
          ∀ g, ((Program.push prev gate).evalJet base l r g).mixed ∈ span U :=
      ⟨T, hT, fun g => Fin.cases hnew (fun h => span_mono hST (hprev h)) g⟩
    cases gate with
    | constant c =>
      exact keep (gate := .constant c) (T := S) (fun _ h => h) hcard (span S).zero_mem
    | input x =>
      exact keep (gate := .input x) (T := S) (fun _ h => h) hcard (span S).zero_mem
    | add a b =>
      exact keep (gate := .add a b) (T := S) (fun _ h => h) hcard
        ((span S).add_mem (hprev a) (hprev b))
    | sub a b =>
      exact keep (gate := .sub a b) (T := S) (fun _ h => h) hcard
        ((span S).sub_mem (hprev a) (hprev b))
    | unary op g =>
      let a := prev.evalJet base l r g
      let x : Factors I J := (a.left, op.second a.value • a.right)
      let T := insert x S
      have hST : S ⊆ T := Finset.subset_insert _ _
      refine keep (gate := .unary op g) (T := T) hST ?_ ?_
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1)
      · exact (span T).add_mem ((span T).smul_mem _ (span_mono hST (hprev g)))
          (product_mem_span (x := x) (Finset.mem_insert_self _ _))
    | binary op g h =>
      let a := prev.evalJet base l r g
      let b := prev.evalJet base l r h
      let x : Factors I J := (a.left, Jet.binaryRowLeft op a b)
      let y : Factors I J := (b.left, Jet.binaryRowRight op a b)
      let T := insert x (insert y S)
      have hST : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      refine keep (gate := .binary op g h) (T := T) hST ?_ ?_
      · have h₁ := Finset.card_insert_le x (insert y S)
        have h₂ := Finset.card_insert_le y S
        dsimp [T, Program.rankBudget, Gate.rankCost]
        omega
      · exact (span T).add_mem
          ((span T).add_mem ((span T).smul_mem _ (span_mono hST (hprev g)))
            ((span T).smul_mem _ (span_mono hST (hprev h))))
          ((span T).add_mem (product_mem_span (x := x) (Finset.mem_insert_self _ _))
            (product_mem_span (x := y) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))

/-- Rank accounting for the syntactic mixed coefficients of all outputs.
The sharper budget counts unary gates once and binary gates twice. -/
theorem coefficientRankAtMost_mixedJet {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (out : L → Fin n) :
    CoefficientRankAtMost
      (fun e : I × (J × L) => (P.evalJet base l r (out e.2.2)).mixed e.1 e.2.1)
      P.rankBudget := by
  classical
  obtain ⟨S, hcard, hspan⟩ := exists_common_factors P base l r
  let e := (Finset.equivFin S).symm
  let z (t : Fin S.card) : Factors I J := (e t).val
  have hz : Set.range (fun t => product (z t).1 (z t).2) =
      (fun w : Factors I J => product w.1 w.2) '' (S : Set _) := by
    ext f
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨z t, (e t).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := e.surjective (⟨w, hw⟩ : S)
      exact ⟨t, by simp [z, ht]⟩
  have hex (o : L) : ∃ c : Fin S.card → ℝ,
      ∑ t, c t • product (z t).1 (z t).2 = (P.evalJet base l r (out o)).mixed := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [hz]
    exact hspan (out o)
  choose c hc using hex
  refine ⟨Fin S.card, Finset.univ, fun t => (z t).1, fun t => (z t).2,
    fun t o => c o t, ?_, ?_⟩
  · simpa using hcard
  · rintro ⟨i, j, o⟩
    have hij := (congrFun (congrFun (hc o) i) j).symm
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, product, mul_comm] using hij

theorem coefficientRankAtMost_mixedJet_twice_nonlinearCount {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (out : L → Fin n) :
    CoefficientRankAtMost
      (fun e : I × (J × L) => (P.evalJet base l r (out e.2.2)).mixed e.1 e.2.1)
      (2 * P.nonlinearCount) := by
  obtain ⟨ι, S, a, b, c, hcard, hcoeff⟩ := coefficientRankAtMost_mixedJet P base l r out
  exact ⟨ι, S, a, b, c, hcard.trans P.rankBudget_le_twice_nonlinearCount, hcoeff⟩

/-! ## Analytic interpretation of the coefficients -/

/-- The first chain rule for a two-argument operation along any scalar curve
through the indicated point. -/
def CurveDeriv (op dx dy : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ {u v : ℝ → ℝ} {s du dv : ℝ}, u s = a → v s = b → HasDerivAt u du s →
    HasDerivAt v dv s → HasDerivAt (fun t => op (u t) (v t)) (dx a b * du + dy a b * dv) s

/-- The first derivative rule holds near the base point. The two rows of
second partials give the derivative rules for the respective first partials
at the base point. -/
structure Binary.DerivativeDataAt (op : Binary) (a b : ℝ) : Prop where
  first : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b), CurveDeriv op.value op.dx op.dy z.1 z.2
  dx : CurveDeriv op.dx op.dxx op.dxy a b
  dy : CurveDeriv op.dy op.dyx op.dyy a b

def Unary.DerivativeDataAt (op : Unary) (a : ℝ) : Prop :=
  (∀ᶠ z in 𝓝 a, HasDerivAt op.value (op.first z) z) ∧
    HasDerivAt op.first (op.second a) a

theorem Unary.exp_derivativeDataAt (a : ℝ) : Unary.exp.DerivativeDataAt a :=
  ⟨Eventually.of_forall Real.hasDerivAt_exp, Real.hasDerivAt_exp a⟩

theorem Unary.log_derivativeDataAt {a : ℝ} (ha : 0 < a) : Unary.log.DerivativeDataAt a := by
  refine ⟨?_, hasDerivAt_inv ha.ne'⟩
  filter_upwards [isOpen_Ioi.mem_nhds ha] with z hz
  exact Real.hasDerivAt_log (ne_of_gt hz)

theorem Binary.mul_derivativeDataAt (a b : ℝ) : Binary.mul.DerivativeDataAt a b := by
  constructor
  · refine Eventually.of_forall fun z => ?_
    intro u v s du dv hu hv hdu hdv
    simpa only [Binary.mul, ← hu, ← hv, mul_comm] using hdu.fun_mul hdv
  · intro u v s du dv _ _ _ hdv
    simpa [Binary.mul] using hdv
  · intro u v s du dv _ _ hdu _
    simpa [Binary.mul] using hdu

theorem Binary.div_derivativeDataAt (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Binary.div.DerivativeDataAt a b := by
  constructor
  · have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b), z.2 ≠ 0 := by
      have hopen : IsOpen {z : ℝ × ℝ | z.2 ≠ 0} :=
        (isClosed_eq continuous_snd continuous_const).isOpen_compl
      exact hopen.mem_nhds hb
    filter_upwards [hnear] with z hz
    intro u v s du dv hu hv hdu hdv
    have hzero : v s ≠ 0 := by rw [hv]; exact hz
    apply (hdu.fun_div hdv hzero).congr_deriv
    change (du * v s - u s * dv) / (v s) ^ 2 =
      z.2⁻¹ * du + (-z.1 / z.2 ^ 2) * dv
    rw [← hu, ← hv]
    field_simp [hzero]
    ring
  · intro u v s du dv hu hv hdu hdv
    have hzero : v s ≠ 0 := by rw [hv]; exact hb
    apply (hdv.fun_inv hzero).congr_deriv
    change -dv / (v s) ^ 2 = 0 * du + (-(b ^ 2)⁻¹) * dv
    rw [← hv]
    field_simp [hzero]
    ring
  · intro u v s du dv hu hv hdu hdv
    have hzero : v s ≠ 0 := by rw [hv]; exact hb
    apply (hdu.fun_neg.fun_div (hdv.fun_pow 2) (pow_ne_zero _ hzero)).congr_deriv
    change (-du * (v s) ^ 2 - (-u s) * ((↑(2 : ℕ) : ℝ) * (v s) ^ 1 * dv)) /
        ((v s) ^ 2) ^ 2 =
      (-(b ^ 2)⁻¹) * du + (2 * a / b ^ 3) * dv
    rw [← hu, ← hv, pow_one]
    field_simp [hzero]
    ring

private def Unary.asBinary (op : Unary) : Binary :=
  ⟨fun x _ => op.value x, fun x _ => op.first x, fun _ _ => 0, fun x _ => op.second x,
    fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

private theorem Unary.asBinary_derivativeDataAt {op : Unary} {a : ℝ}
    (h : op.DerivativeDataAt a) (b : ℝ) : op.asBinary.DerivativeDataAt a b := by
  constructor
  · have ht : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (a, b)) (𝓝 a) :=
      continuous_fst.continuousAt
    filter_upwards [ht.eventually h.1] with z hz
    intro u v s du dv hu hv hdu hdv
    rw [← hu] at hz
    simpa only [Unary.asBinary, ← hu, zero_mul, add_zero, Function.comp_def] using
      hz.comp s hdu
  · intro u v s du dv hu hv hdu hdv
    have h₂ := h.2
    rw [← hu] at h₂
    simpa only [Unary.asBinary, ← hu, zero_mul, add_zero, Function.comp_def] using
      h₂.comp s hdu
  · intro u v s du dv hu hv hdu hdv
    simpa [Unary.asBinary] using (hasDerivAt_const s (0 : ℝ))

def leftSlope (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := deriv (fun s => f s t) 0

/-- Genuine derivatives of a two-variable slice. The nearby condition ensures
that the outer derivative differentiates actual first derivatives. -/
structure SliceJet (f : ℝ → ℝ → ℝ) (a dl dr dm : ℝ) : Prop where
  value : f 0 0 = a
  left : HasDerivAt (fun s => f s 0) dl 0
  right : HasDerivAt (f 0) dr 0
  nearbyLeft : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => f s t) 0
  mixed : HasDerivAt (leftSlope f) dm 0

theorem SliceJet.constant (a : ℝ) : SliceJet (fun _ _ => a) a 0 0 0 := by
  refine ⟨rfl, hasDerivAt_const _ _, hasDerivAt_const _ _,
    Eventually.of_forall fun _ => (hasDerivAt_const _ _).differentiableAt, ?_⟩
  have hzero : leftSlope (fun _ _ => a) = fun _ => 0 :=
    funext fun _ => (hasDerivAt_const (0 : ℝ) a).deriv
  rw [hzero]
  exact hasDerivAt_const _ _

theorem SliceJet.affine (a l r : ℝ) :
    SliceJet (fun s t => a + s * l + t * r) a l r 0 := by
  have hleft (t : ℝ) : HasDerivAt (fun s => a + s * l + t * r) l 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const l).const_add a).add_const (t * r)
  have hright : HasDerivAt (fun t => a + 0 * l + t * r) r 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const r).const_add (a + 0 * l)
  refine ⟨by simp, hleft 0, hright,
    Eventually.of_forall fun t => (hleft t).differentiableAt, ?_⟩
  have heq : leftSlope (fun s t => a + s * l + t * r) = fun _ => l := by
    funext t
    exact (hleft t).deriv
  rw [heq]
  exact hasDerivAt_const _ _

theorem SliceJet.add {f g : ℝ → ℝ → ℝ} {a b al bl ar br am bm : ℝ}
    (hf : SliceJet f a al ar am) (hg : SliceJet g b bl br bm) :
    SliceJet (fun s t => f s t + g s t) (a + b) (al + bl) (ar + br) (am + bm) := by
  have hnear :
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => f s t + g s t) 0 := by
    filter_upwards [hf.nearbyLeft, hg.nearbyLeft] with t ht ht'
    exact ht.add ht'
  have heq : leftSlope (fun s t => f s t + g s t) =ᶠ[𝓝 0]
      fun t => leftSlope f t + leftSlope g t := by
    filter_upwards [hf.nearbyLeft, hg.nearbyLeft] with t ht ht'
    exact (ht.hasDerivAt.add ht'.hasDerivAt).deriv
  exact ⟨by rw [hf.value, hg.value], hf.left.add hg.left, hf.right.add hg.right, hnear,
    (hf.mixed.add hg.mixed).congr_of_eventuallyEq heq⟩

theorem SliceJet.sub {f g : ℝ → ℝ → ℝ} {a b al bl ar br am bm : ℝ}
    (hf : SliceJet f a al ar am) (hg : SliceJet g b bl br bm) :
    SliceJet (fun s t => f s t - g s t) (a - b) (al - bl) (ar - br) (am - bm) := by
  have hnear :
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => f s t - g s t) 0 := by
    filter_upwards [hf.nearbyLeft, hg.nearbyLeft] with t ht ht'
    exact ht.sub ht'
  have heq : leftSlope (fun s t => f s t - g s t) =ᶠ[𝓝 0]
      fun t => leftSlope f t - leftSlope g t := by
    filter_upwards [hf.nearbyLeft, hg.nearbyLeft] with t ht ht'
    exact (ht.hasDerivAt.sub ht'.hasDerivAt).deriv
  exact ⟨by rw [hf.value, hg.value], hf.left.sub hg.left, hf.right.sub hg.right, hnear,
    (hf.mixed.sub hg.mixed).congr_of_eventuallyEq heq⟩

/-- The products in the binary gate's syntactic jet agree with the ordinary
mixed derivative under its derivative rules. -/
theorem SliceJet.binary (op : Binary) {f g : ℝ → ℝ → ℝ}
    {a b : Jet I J} (i : I) (j : J)
    (hf : SliceJet f a.value (a.left i) (a.right j) (a.mixed i j))
    (hg : SliceJet g b.value (b.left i) (b.right j) (b.mixed i j))
    (hop : op.DerivativeDataAt a.value b.value) :
    SliceJet (fun s t => op.value (f s t) (g s t)) (Jet.binary op a b).value
      ((Jet.binary op a b).left i) ((Jet.binary op a b).right j)
      ((Jet.binary op a b).mixed i j) := by
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ),
      CurveDeriv op.value op.dx op.dy (f 0 t) (g 0 t) := by
    have h : Tendsto (fun t => (f 0 t, g 0 t)) (𝓝 (0 : ℝ)) (𝓝 (f 0 0, g 0 0)) :=
      hf.right.continuousAt.prodMk hg.right.continuousAt
    rw [hf.value, hg.value] at h
    exact h.eventually hop.first
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => op.value (f s t) (g s t))
        (op.dx (f 0 t) (g 0 t) * leftSlope f t +
          op.dy (f 0 t) (g 0 t) * leftSlope g t) 0 := by
    filter_upwards [hlocal, hf.nearbyLeft, hg.nearbyLeft] with t ht hd hd'
    exact ht rfl rfl hd.hasDerivAt hd'.hasDerivAt
  have hfirst : CurveDeriv op.value op.dx op.dy a.value b.value := hop.first.self_of_nhds
  have hleft := hfirst (u := fun s => f s 0) (v := fun s => g s 0) (s := 0)
    hf.value hg.value hf.left hg.left
  have hright := hfirst (u := f 0) (v := g 0) (s := 0) hf.value hg.value hf.right hg.right
  have hdx := hop.dx (u := f 0) (v := g 0) (s := 0) hf.value hg.value hf.right hg.right
  have hdy := hop.dy (u := f 0) (v := g 0) (s := 0) hf.value hg.value hf.right hg.right
  have heq : leftSlope (fun s t => op.value (f s t) (g s t)) =ᶠ[𝓝 0]
      fun t => op.dx (f 0 t) (g 0 t) * leftSlope f t +
        op.dy (f 0 t) (g 0 t) * leftSlope g t := by
    filter_upwards [hnear] with t ht
    exact ht.deriv
  have hlf : leftSlope f 0 = a.left i := hf.left.deriv
  have hlg : leftSlope g 0 = b.left i := hg.left.deriv
  refine ⟨by simp only [Jet.binary, hf.value, hg.value], ?_, ?_,
    hnear.mono fun _ h => h.differentiableAt, ?_⟩
  · simpa only [Jet.binary, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hleft
  · simpa only [Jet.binary, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hright
  · have hm := ((hdx.fun_mul hf.mixed).fun_add (hdy.fun_mul hg.mixed)).congr_of_eventuallyEq heq
    apply hm.congr_deriv
    simp only [Jet.binary, Jet.binaryRowLeft, Jet.binaryRowRight, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, product, hlf, hlg, hf.value, hg.value]
    ring

theorem SliceJet.unary (op : Unary) {f : ℝ → ℝ → ℝ} {a : Jet I J} (i : I) (j : J)
    (hf : SliceJet f a.value (a.left i) (a.right j) (a.mixed i j))
    (hop : op.DerivativeDataAt a.value) :
    SliceJet (fun s t => op.value (f s t)) (Jet.unary op a).value ((Jet.unary op a).left i)
      ((Jet.unary op a).right j) ((Jet.unary op a).mixed i j) := by
  have h := SliceJet.binary op.asBinary i j hf
    (b := Jet.constant (I := I) (J := J) 0) (SliceJet.constant 0)
    (Unary.asBinary_derivativeDataAt hop 0)
  simpa [Unary.asBinary, Jet.constant, Jet.binary, Jet.binaryRowLeft, Jet.binaryRowRight,
    Jet.unary, product, smul_eq_mul] using h

/-- The supplied first and second derivative rules are valid at all gate
inputs at the chosen base. For the standard gates this holds when the
division operands are nonzero and logarithm operands positive. -/
def Program.HasDerivativeDataAt (base : X → ℝ) {n : ℕ} : Program X n → Prop
  | .empty => True
  | .push prev gate => prev.HasDerivativeDataAt base ∧ match gate with
    | .unary op a => op.DerivativeDataAt (prev.eval base a)
    | .binary op a b => op.DerivativeDataAt (prev.eval base a) (prev.eval base b)
    | _ => True

/-- A regular base for the standard arithmetic and extended arithmetic
models. The only additional unary operations in the extended model are
exponential and logarithm. -/
def Program.StandardRegularAt (base : X → ℝ) {n : ℕ} : Program X n → Prop
  | .empty => True
  | .push prev gate => prev.StandardRegularAt base ∧ match gate with
    | .unary op a => op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval base a)
    | .binary op _ b => op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0)
    | _ => True

theorem Program.hasDerivativeDataAt_of_standardRegularAt {n : ℕ} (P : Program X n)
    (base : X → ℝ) (h : P.StandardRegularAt base) : P.HasDerivativeDataAt base := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    refine ⟨ih h.1, ?_⟩
    cases gate with
    | constant _ => trivial
    | input _ => trivial
    | add _ _ => trivial
    | sub _ _ => trivial
    | unary op a =>
      have hop : op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval base a) := h.2
      rcases hop with rfl | ⟨rfl, ha⟩
      · exact Unary.exp_derivativeDataAt _
      · exact Unary.log_derivativeDataAt ha
    | binary op a b =>
      have hop : op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0) := h.2
      rcases hop with rfl | ⟨rfl, hb⟩
      · exact Binary.mul_derivativeDataAt _ _
      · exact Binary.div_derivativeDataAt _ hb

theorem Program.evalJet_value_eq_eval {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (g : Fin n) :
    (P.evalJet base l r g).value = P.eval base g := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ ih g
    simp only [Program.eval, Program.evalJet, Program.runWith, Fin.cons_zero]
    change (gate.runWith _ _ _ _ _ _ (prev.evalJet base l r)).value =
      gate.runWith _ _ _ _ _ _ (prev.eval base)
    cases gate <;> simp [Gate.runWith, Jet.constant, Jet.input, Jet.add, Jet.sub, Jet.unary,
      Jet.binary, ih]

/-- Actual mixed derivatives of the straight-line program along any chosen
pair of affine input lines are its computed mixed coefficients. -/
theorem Program.evalJet_realizes {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (i : I) (j : J)
    (h : P.HasDerivativeDataAt base) (g : Fin n) :
    let a := P.evalJet base l r g
    SliceJet (fun s t => P.eval (fun x => base x + s * l x i + t * r x j) g)
      a.value (a.left i) (a.right j) (a.mixed i j) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hp : prev.HasDerivativeDataAt base := h.1
    have hprev := ih hp
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact SliceJet.constant a
    | input x => exact SliceJet.affine (base x) (l x i) (r x j)
    | add a b => exact SliceJet.add (hprev a) (hprev b)
    | sub a b => exact SliceJet.sub (hprev a) (hprev b)
    | unary op a =>
      have hop : op.DerivativeDataAt (prev.eval base a) := h.2
      rw [← prev.evalJet_value_eq_eval base l r a] at hop
      exact SliceJet.unary op i j (hprev a) hop
    | binary op a b =>
      have hop : op.DerivativeDataAt (prev.eval base a) (prev.eval base b) := h.2
      rw [← prev.evalJet_value_eq_eval base l r a, ← prev.evalJet_value_eq_eval base l r b] at hop
      exact SliceJet.binary op i j (hprev a) (hprev b) hop

/-- The real mixed derivative tensor of a scalar straight-line program
has rank at most twice its nonlinear gate count. The columns of the two
direction maps are supplied as functions on the input coordinates. -/
theorem coefficientRankAtMost_mixedDerivative {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (out : L → Fin n)
    (h : P.HasDerivativeDataAt base) :
    CoefficientRankAtMost (fun e : I × (J × L) =>
      deriv (leftSlope fun s t => P.eval
        (fun x => base x + s * l x e.1 + t * r x e.2.1) (out e.2.2)) 0)
      (2 * P.nonlinearCount) := by
  have heq : (fun e : I × (J × L) => deriv (leftSlope fun s t =>
      P.eval (fun x => base x + s * l x e.1 + t * r x e.2.1) (out e.2.2)) 0) =
      fun e => (P.evalJet base l r (out e.2.2)).mixed e.1 e.2.1 := by
    funext e
    exact (P.evalJet_realizes base l r e.1 e.2.1 h (out e.2.2)).mixed.deriv
  rw [heq]
  exact coefficientRankAtMost_mixedJet_twice_nonlinearCount P base l r out

/-- Mixed derivative rank bound for the standard gates at a regular point,
including circuits with both exponential and logarithm. -/
theorem coefficientRankAtMost_mixedDerivative_of_standardRegularAt {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (out : L → Fin n)
    (h : P.StandardRegularAt base) :
    CoefficientRankAtMost (fun e : I × (J × L) =>
      deriv (leftSlope fun s t => P.eval
        (fun x => base x + s * l x e.1 + t * r x e.2.1) (out e.2.2)) 0)
      (2 * P.nonlinearCount) :=
  coefficientRankAtMost_mixedDerivative P base l r out
    (P.hasDerivativeDataAt_of_standardRegularAt base h)

section Frechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_affineLine (b d : E) (u : ℝ) :
    HasDerivAt (fun t : ℝ => b + t • d) d u := by
  simpa using ((hasDerivAt_id u).smul_const d).const_add b

/-- The slice convention used above agrees with the derivative of the
Fréchet derivative. The outer derivative supplies the right direction. -/
theorem mixedSlice_eq_secondFDeriv {F : E → ℝ} {b x y : E}
    {D : E →L[ℝ] (E →L[ℝ] ℝ)}
    (hnear : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (b + t • y))
    (hsecond : HasFDerivAt (fderiv ℝ F) D b) :
    deriv (leftSlope fun s t => F (b + t • y + s • x)) 0 = D y x := by
  have heq : leftSlope (fun s t => F (b + t • y + s • x)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ F (b + t • y) x := by
    filter_upwards [hnear] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_affineLine (b + t • y) x 0)
      (by simp)).deriv
  have hpath : HasDerivAt (fun t : ℝ => fderiv ℝ F (b + t • y)) (D y) 0 :=
    hsecond.comp_hasDerivAt_of_eq 0 (hasDerivAt_affineLine b y 0) (by simp)
  simpa using
    ((hpath.clm_apply (hasDerivAt_const (0 : ℝ) x)).congr_of_eventuallyEq heq).deriv

end Frechet

end MatrixComplexity.MatrixProductVerification.AnalyticRank
