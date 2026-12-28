import MatrixComplexityLean.TrafficLayout

/-! # The input frame and the exact score identity -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {G : ℕ} (e : Layout G s n d)
open ExactPolynomialAttention.JetCircuit (line)

def put (a : Qry G s → Data (Slot s)) (b : Key G s → Data (Slot s)) (c : Data (Key G s)) :
    Data (Inputs n d) :=
  Sum.elim (Sum.elim
    (fun x => fill e.q (fun i => fill e.u (a i) x.2) x.1)
    (fun x => fill e.k (fun j => fill e.u (b j) x.2) x.1))
    (fill e.k c)

theorem put_add (a a' : Qry G s → Data (Slot s)) (b b' : Key G s → Data (Slot s))
    (c c' : Data (Key G s)) :
    put e (a+a') (b+b') (c+c') = put e a b c + put e a' b' c' := by
  funext i
  rcases i with (i|i)|i
  · simp only [put,Sum.elim_inl,Pi.add_apply,fill_add]
    exact congrFun (fill_add e.q (fun j => fill e.u (a j) i.2)
      (fun j => fill e.u (a' j) i.2)) i.1
  · simp only [put,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,fill_add]
    exact congrFun (fill_add e.k (fun j => fill e.u (b j) i.2)
      (fun j => fill e.u (b' j) i.2)) i.1
  · exact congrFun (fill_add e.k c c') _

def marker : Data (Inputs n d) :=
  put e (fun x => Sum.elim (fun _ => (x.1.val:ℝ)) 0)
    (fun y => Sum.elim (fun _ => (y.1.val:ℝ))
      (Sum.elim (fun j => if j=y.2.1 then sign y.2.2.1 else 0) 0))
    (fun y => sign y.2.2.1 * sign y.2.2.2)

def qMove (z : Data (Bank G s)) (x : Qry G s) : Data (Slot s) :=
  Sum.elim 0 (Sum.elim (Xc z x.1 x.2) (Yc z x.1 x.2))
def kMove (z : Data (Bank G s)) (y : Key G s) : Data (Slot s) :=
  Sum.elim 0 (Sum.elim 0 (fun c => sign y.2.2.2 * mix z y.1 y.2.1 c))

def marked : Frame (Inputs n d) (Bank G s) where
  base := marker e
  variation z := put e (qMove z) (kMove z) 0
  add z z' := by
    rw [← put_add,zero_add]
    congr 1
    · funext i k;rcases k with _|(_|_) <;> simp [qMove,Xc,Yc]
    · funext i k;rcases k with _|(_|_) <;> simp [kMove,mix_add,mul_add]

def probe (z : Data (Bank G s)) (t : ℝ) :=
  line (marked e).base ((marked e).variation z) t

@[simp] theorem probe_val (z : Data (Bank G s)) (t : ℝ) (y : Key G s) :
    probe e z t (vPort (e.k y)) = sign y.2.2.1 * sign y.2.2.2 := by
  simp [probe,line,marked,vPort,put,marker]

theorem probe_off (z : Data (Bank G s)) (t : ℝ) {y : Fin n} (h : y ∉ range e.k) :
    probe e z t (vPort y) = 0 := by
  simp [probe,line,marked,vPort,put,marker,fill_off _ _ h]

def innerMix (z : Data (Bank G s)) (g : Fin G) (i : Fin s) (k : Fin G) (j : Fin s) :=
  ∑ c, Yc z g i c * mix z k j c

theorem probe_score (z : Data (Bank G s)) (t : ℝ) (g : Fin G) (i : Fin s)
    (k : Fin G) (j : Fin s) (σ τ : Bool) :
    score (probe e z t) (e.q (g,i)) (e.k (k,j,σ,τ)) =
      g.val * (k.val:ℝ) + sign σ * (t*Xc z g i j) + sign τ * (t*(t*innerMix z g i k j)) := by
  let x := probe e z t
  let f := fun a => x (qPort (e.q (g,i)) a) * x (kPort (e.k (k,j,σ,τ)) a)
  have he : (∑ a : Slot s, f (e.u a)) = ∑ a, f a := by
    apply Fintype.sum_of_injective e.u e.u.injective
    · intro a ha
      simp [f,x,probe,line,marked,marker,put,qPort,fill_off _ _ ha]
    · intro a; rfl
  change (∑ a, f a) = _
  rw [← he,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [f,x,probe,line,marked,marker,put,qPort,kPort,qMove,kMove,mul_ite,innerMix]
  rw [← add_assoc]
  simp only [Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro c _
    ring

end MatrixComplexity.Communication
