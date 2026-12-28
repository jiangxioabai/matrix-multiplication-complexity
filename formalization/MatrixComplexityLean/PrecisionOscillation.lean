import MatrixComplexityLean.PrecisionChain
import MatrixComplexityLean.CircuitGradientWork

/-! # A uniform crossing bound for bounded-work arithmetic paths -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


namespace Oscillation

variable {L L' : List Fn} {f g : Fn} {U : Set ℝ}

variable [Fintype X]

theorem restrict (P : Program X n) (x v : Data X) (hu : U.Nonempty)
    (hr : ∀ t ∈ U, P.StandardRegularAt (fun i => x i+t*v i)) :
    ∃ L : List Fn, L.length ≤ 2*P.arithmeticCount ∧ Chain U L ∧
      ∀ g : Fin n, Atom U L (fun t => P.eval (fun i => x i+t*v i) g) := by
  let ρ (t : ℝ) : Data X := fun i => x i + t*v i
  have han (t : ℝ) : AnalyticAt ℝ ρ t :=
    analyticAt_pi_iff.mpr fun _ => analyticAt_const.fun_add
      ((show AnalyticAt ℝ (fun s : ℝ => s) t from analyticAt_id).fun_mul analyticAt_const)
  induction P with
  | empty => exact ⟨[],le_rfl,.nil,fun g => Fin.elim0 g⟩
  | @push n P G ih =>
    obtain ⟨L,hl,hc,hp⟩ := ih (fun t ht => (hr t ht).1)
    have ha (t : ℝ) (ht : t ∈ U) :
        AnalyticAt ℝ (fun s => (P.push G).eval (ρ s) 0) t :=
      ((P.push G).analyticAt_eval (ρ t) (hr t ht) 0).comp (f:=ρ) (han t)
    have step : Step U L (fun t => (P.push G).eval (ρ t) 0) (2*G.arithmeticCost) := by
      obtain ⟨t,ht⟩ := hu
      cases G with
      | constant c => exact ⟨L,by simp,le_rfl,by omega,hc,fun _ _ => analyticAt_const,
          (Poly.const (L:=L) c).mono (by decide),fun _ => 0,(Poly.const (L:=L) 0).mono (by omega),
          fun _ _ => hasDerivAt_const _ _⟩
      | input i => exact ⟨L,by simp,le_rfl,by omega,hc,ha,.affine (x i) (v i),
          fun _ => v i,(Poly.const (L:=L) (v i)).mono (by omega),fun s _ => by
            simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const (v i)).const_add (x i))⟩
      | add i j => exact once hc (add hc (hp i) (hp j))
      | sub i j => exact once hc (sub hc (hp i) (hp j))
      | unary op i =>
        have h : op = Unary.exp ∨ (op = Unary.log ∧ 0 < P.eval (ρ t) i) := (hr t ht).2
        rcases h with rfl | ⟨rfl,_⟩
        · exact once hc (exp hc (hp i))
        · refine log hc (hp i) ?_ ha
          intro s hs
          have ho : Unary.log = Unary.exp ∨ (Unary.log = Unary.log ∧ 0 < P.eval (ρ s) i) :=
            (hr s hs).2
          rcases ho with h | h
          · have he := congrArg (fun u : Unary => u.value 0) h
            norm_num [Unary.log,Unary.exp] at he
          · exact h.2.ne'
      | binary op i j =>
        have h : op = Binary.mul ∨ (op = Binary.div ∧ P.eval (ρ t) j ≠ 0) := (hr t ht).2
        rcases h with rfl | ⟨rfl,_⟩
        · exact once hc (mul hc (hp i) (hp j))
        · refine divide hc (hp i) (hp j) ?_
          intro s hs
          have ho : Binary.div = Binary.mul ∨ (Binary.div = Binary.div ∧ P.eval (ρ s) j ≠ 0) :=
            (hr s hs).2
          rcases ho with h | h
          · have he := congrArg (fun u : Binary => u.value 1 2) h
            norm_num [Binary.div,Binary.mul] at he
          · exact h.2
    obtain ⟨W,hw,hlw,hw',hch,hf⟩ := step
    refine ⟨W,by rw [Program.arithmeticCount]; omega,hch,?_⟩
    exact fun g => Fin.cases hf (fun j => (hp j).weaken hw hlw) g

/-- Khovanskii's univariate bound with the regular-value theorem,
at a pair of opposite levels, for polynomials of degree at most one. -/
def Khovanskii : Prop :=
  ∀ (l r q : ℝ) (L : List Fn) (f : Fn), l < r → 0 < q → Chain (Ioo l r) L → Poly L 1 f →
    ∃ u ∈ Ioo q (2*q), ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo l r ∧ |f t| = u) →
      S.card ≤ 2 * 2^(L.length*(L.length-1)/2) * (2*L.length+2)^L.length

def crossings (s : ℕ) := 2^(100*(s+2)^2)

theorem below_crossings (hr : r ≤ 2*s) :
    2 * 2^(r*(r-1)/2) * (2*r+2)^r ≤ crossings s := by
  calc
    _ ≤ 2^1 * 2^(r*r) * (2^(2*r+2))^r := by
      rw [pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))))
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [← pow_add,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem levels (kh : Khovanskii) {F : Data X → ℝ} {V : Set (Data X)}
    (hf : EAC V (fun x (_ : Unit) => F x) s)
    (x v : Data X) {l r q : ℝ} (hl : l < r) (hq : 0 < q)
    (hr : ∀ t ∈ Ioo l r, (fun i => x i+t*v i) ∈ V) :
    ∃ u ∈ Ioo q (2*q), (∀ t ∈ Ioo l r, ContinuousAt (fun a => F (fun i => x i+a*v i)) t) ∧
      ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo l r ∧ |F (fun i => x i+t*v i)| = u) →
        S.card ≤ crossings s := by
  obtain ⟨C,hc,_,he⟩ := hf
  let ρ := fun (t : ℝ) i => x i+t*v i
  obtain ⟨L,hl',hch,hat⟩ := restrict C.program x v (nonempty_Ioo.mpr hl)
    (fun t ht => (he _ (hr t ht)).1)
  let o := C.port ()
  have hv (t) (ht : t ∈ Ioo l r) : C.program.eval (ρ t) o = F (ρ t) :=
    congrFun (he _ (hr t ht)).2 ()
  obtain ⟨u,hu,hU⟩ := kh l r q L _ hl hq hch (hat o).value
  refine ⟨u,hu,?_,fun S hS => (hU S ?_).trans (below_crossings
    (hl'.trans (Nat.mul_le_mul_left 2 hc)))⟩
  · intro t ht
    apply ((hat o).analytic t ht).continuousAt.congr
    exact (isOpen_Ioo.eventually_mem ht).mono hv
  · intro t ht
    exact ⟨(hS t ht).1, (congrArg abs (hv t (hS t ht).1)).trans (hS t ht).2⟩

end Oscillation

end MatrixComplexity.AttentionPrecision
