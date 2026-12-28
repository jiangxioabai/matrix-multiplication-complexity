import MatrixComplexityLean.PrecisionModel
import MatrixComplexityLean.VerificationPathAnalyticity

/-! # Univariate Pfaffian chains and single-gate extensions -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


namespace Oscillation

abbrev Fn := ℝ → ℝ
variable {L L' : List Fn} {f g : Fn} {U : Set ℝ}

inductive Poly (L : List Fn) : ℕ → Fn → Prop where
  | const (c : ℝ) : Poly L 0 (fun _ => c)
  | affine (x v : ℝ) : Poly L 1 (fun t => x+t*v)
  | var {f : Fn} (h : f ∈ L) : Poly L 1 f
  | add {f g : Fn} {a : ℕ} (h : Poly L a f) (k : Poly L a g) : Poly L a (fun t => f t+g t)
  | sub {f g : Fn} {a : ℕ} (h : Poly L a f) (k : Poly L a g) : Poly L a (fun t => f t-g t)
  | neg {f : Fn} {a : ℕ} (h : Poly L a f) : Poly L a (fun t => -f t)
  | mul {f g : Fn} {a b : ℕ} (h : Poly L a f) (k : Poly L b g) : Poly L (a+b) (fun t => f t*g t)
  | mono {f : Fn} {a b : ℕ} (h : Poly L a f) (hle : a ≤ b) : Poly L b f

theorem Poly.extend (h : Poly L a f) (hl : L ⊆ L') : Poly L' a f := by
  induction h with
  | const c => exact .const c
  | affine x v => exact .affine x v
  | var h => exact .var (hl h)
  | add _ _ i j => exact .add i j
  | sub _ _ i j => exact .sub i j
  | neg _ i => exact .neg i
  | mul _ _ i j => exact .mul i j
  | mono _ h i => exact .mono i h

structure Atom (U : Set ℝ) (L : List Fn) (f : Fn) : Prop where
  analytic : ∀ x ∈ U, AnalyticAt ℝ f x
  value : Poly L 1 f
  derivative : ∃ df, Poly L (2*L.length + 1) df ∧ ∀ x ∈ U, HasDerivAt f (df x) x

inductive Chain (U : Set ℝ) : List Fn → Prop where
  | nil : Chain U []
  | cons {L : List Fn} {f : Fn} (h : Chain U L) (ha : Atom U (f::L) f) : Chain U (f::L)

def Step (U : Set ℝ) (L : List Fn) (f : Fn) (k : ℕ) :=
  ∃ W, L ⊆ W ∧ L.length ≤ W.length ∧ W.length ≤ L.length+k ∧ Chain U W ∧ Atom U W f

theorem Atom.weaken (h : Atom U L f) (hl : L ⊆ L') (hk : L.length ≤ L'.length) :
    Atom U L' f := by
  obtain ⟨df,hd,hf⟩ := h.derivative
  exact ⟨h.analytic,h.value.extend hl,df,(hd.extend hl).mono (by omega),hf⟩

theorem Poly.push (h : Poly L a f) (g : Fn) : Poly (g::L) a f :=
  h.extend (by simp)

theorem new_atom (hc : Chain U L) (ha : ∀ x ∈ U, AnalyticAt ℝ f x)
    {df : Fn} (hd : Poly (f::L) a df) (he : a ≤ 2*L.length+3)
    (hf : ∀ x ∈ U, HasDerivAt f (df x) x) : Atom U (f::L) f :=
  ⟨ha,.var (by simp),df,hd.mono (by simp; omega),hf⟩

theorem add (hc : Chain U L) (h : Atom U L f) (j : Atom U L g) :
    Atom U ((fun t => f t + g t)::L) (fun t => f t + g t) := by
  obtain ⟨df,hd,hf⟩ := h.derivative
  obtain ⟨dg,he,hg⟩ := j.derivative
  exact new_atom hc (fun x hx => (h.analytic x hx).fun_add (j.analytic x hx))
    ((hd.add he).push _) (by omega) (fun x hx => (hf x hx).add (hg x hx))

theorem sub (hc : Chain U L) (h : Atom U L f) (j : Atom U L g) :
    Atom U ((fun t => f t - g t)::L) (fun t => f t - g t) := by
  obtain ⟨df,hd,hf⟩ := h.derivative
  obtain ⟨dg,he,hg⟩ := j.derivative
  exact new_atom hc (fun x hx => (h.analytic x hx).fun_sub (j.analytic x hx))
    ((hd.sub he).push _) (by omega) (fun x hx => (hf x hx).sub (hg x hx))

theorem mul (hc : Chain U L) (h : Atom U L f) (j : Atom U L g) :
    Atom U ((fun t => f t * g t)::L) (fun t => f t * g t) := by
  obtain ⟨df,hd,hf⟩ := h.derivative
  obtain ⟨dg,he,hg⟩ := j.derivative
  refine new_atom hc (fun x hx => (h.analytic x hx).fun_mul (j.analytic x hx))
    (((hd.mul j.value).add ((h.value.mul he).mono (by omega))).push _) (by omega) ?_
  exact fun x hx => (hf x hx).mul (hg x hx)

theorem inv (hc : Chain U L) (h : Atom U L f) (hn : ∀ x ∈ U, f x ≠ 0) :
    Atom U ((fun t => (f t)⁻¹)::L) (fun t => (f t)⁻¹) := by
  obtain ⟨df,hd,hf⟩ := h.derivative
  let r := fun t => (f t)⁻¹
  have hr : Poly (r::L) 1 r := .var (by simp)
  refine new_atom hc (fun x hx => (h.analytic x hx).inv (hn x hx))
    (((hd.push r).mul (hr.mul hr)).neg) (by omega) ?_
  intro x hx
  simpa [r,div_eq_mul_inv,pow_two,neg_mul,mul_assoc] using! (hf x hx).inv (hn x hx)

theorem exp (hc : Chain U L) (h : Atom U L f) :
    Atom U ((fun t => Real.exp (f t))::L) (fun t => Real.exp (f t)) := by
  obtain ⟨df,hd,hf⟩ := h.derivative
  let r := fun t => Real.exp (f t)
  have hr : Poly (r::L) 1 r := .var (by simp)
  exact new_atom hc (fun x hx => analyticAt_rexp.comp (h.analytic x hx))
    (hr.mul (hd.push r)) (by omega) fun x hx => (hf x hx).exp

theorem twice (hc : Chain U L) {r : Fn}
    (hr : Atom U (r::L) r) (hf : Atom U (f::r::L) f) : Step U L f 2 :=
  ⟨_,by simp,by simp; omega,by simp, (hc.cons hr).cons hf,hf⟩

theorem once (hc : Chain U L) (hf : Atom U (f::L) f) : Step U L f 2 :=
  ⟨_,by simp,by simp,by simp,hc.cons hf,hf⟩

theorem divide (hc : Chain U L) (h : Atom U L f) (j : Atom U L g)
    (hn : ∀ x ∈ U, g x ≠ 0) : Step U L (fun t => f t / g t) 2 := by
  have hr := inv hc j hn
  simp only [div_eq_mul_inv]
  exact twice hc hr (mul (hc.cons hr) (h.weaken (by simp) (by simp)) hr)

theorem log (hc : Chain U L) (h : Atom U L f)
    (hn : ∀ x ∈ U, f x ≠ 0) (ha : ∀ x ∈ U, AnalyticAt ℝ (fun t => Real.log (f t)) x) :
    Step U L (fun t => Real.log (f t)) 2 := by
  have hr := inv hc h hn
  obtain ⟨df,hd,hf⟩ := h.derivative
  refine twice hc hr (new_atom (hc.cons hr) ha
    ((((hd.push _).mul hr.value)).push _) (by simp; omega) ?_)
  intro x hx
  simpa only [div_eq_mul_inv] using (hf x hx).log (hn _ hx)

end Oscillation

end MatrixComplexity.AttentionPrecision
