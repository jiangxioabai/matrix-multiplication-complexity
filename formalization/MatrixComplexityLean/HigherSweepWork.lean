import MatrixComplexityLean.HigherOrientation

/-! # Division-free synthesis with four rectangular matrix products -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open ArithmeticFormula
variable {j b l k : ℕ}

abbrev Raw (n m j b : ℕ) :=
  (Fin m × Row n m) ⊕ (Row j b × Pair m) ⊕ (Fin m × Row m n) ⊕ (Row j b × Pair n)

def unpack (x : Data (Raw n m j b)) : Four n m j b :=
  ⟨fun i s p => x (.inl (i,s,p)),fun h v p r => x (.inr (.inl ((h,v),p,r))),
   fun i r t => x (.inr (.inr (.inl (i,r,t)))),
   fun h v t s => x (.inr (.inr (.inr ((h,v),t,s))))⟩

def sweepWork (n k m j b l : ℕ) :=
  l*n*(j*k)*(m*2) + rectWork (l*n) (j*k) (b*k)

def halfWork (n m j b l : ℕ) :=
  sweepWork n m m j b l + sweepWork m n m j b l + l*(b*(n*m))*2

def crossWork (n m j b l : ℕ) := halfWork n m j b l + halfWork n m j b l + 1

theorem sweep_work [Fintype X] (W : Four.Coeff l m j)
    (A : Fin m → Fin n → Fin k → X) (B : Fin j → Fin b → Fin k → Fin k → X) :
    DF (fun x : Data X => Four.sweep W (fun i s p => x (A i s p))
      (fun h v p r => x (B h v p r))) (sweepWork n k m j b l) := by
  let e (z : Row l n × Row j k) (i : Fin m) : Formula X :=
    .binary .mul (.scalar (W z.1.1 i z.2.1)) (.read (A i z.1.2 z.2.2))
  have hf := df_formula_bound (fun z => Formula.total (e z))
    (f := fun (x : Data X) (z : Row l n × Row j k) =>
      ∑ i, (W z.1.1 i z.2.1:ℝ) * x (A i z.1.2 z.2.2))
    (by intro x z; rw [Formula.total_value]; rfl)
    (fun z => Formula.total_bound (e z) (s:=1) (fun _ => le_rfl))
  have hh := (rectWork_spec (l*n) (j*k) (b*k)).call
    (I:=Row l n) (J:=Row j k) (K:=Row b k)
    (by simp) (by simp) (by simp) hf.keepInputs
    (fun a c => .inr (a,c)) (fun c d => .inl (B c.1 d.1 c.2 d.2))
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  exact hh

theorem half_work (W T : Four.Coeff l m j) :
    DF (fun (x : Data (Raw n m j b)) (_ : Unit) => (unpack x).oriented W T)
      (halfWork n m j b l) := by
  have ha := sweep_work W (X:=Raw n m j b) (n:=n) (k:=m) (b:=b)
    (fun i s p => .inl (i,s,p)) (fun h v p r => .inr (.inl ((h,v),p,r)))
  have hc := sweep_work T (X:=Raw n m j b) (n:=m) (k:=n) (b:=b)
    (fun i r t => .inr (.inr (.inl (i,r,t))))
    (fun h v t s => .inr (.inr (.inr ((h,v),t,s))))
  have hh := (ha.pair hc).thenDo (df_dot
    (fun (_ : Unit) (z : Fin l × Fin b × Row n m) =>
      .inl ((z.1,z.2.2.1),(z.2.1,z.2.2.2)))
    (fun _ z => .inr ((z.1,z.2.2.2),(z.2.1,z.2.2.1))))
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,one_mul] at hh
  exact hh

def turned : Raw n m j b → Raw n m j b
  | .inl (i,s,p) => .inr (.inr (.inl (i,p,s)))
  | .inr (.inl (v,p,r)) => .inr (.inl (v,r,p))
  | .inr (.inr (.inl (i,r,t))) => .inl (i,t,r)
  | .inr (.inr (.inr (v,t,s))) => .inr (.inr (.inr (v,s,t)))

theorem cross_work (S : Crossing m j l) :
    DF (fun (x : Data (Raw n m j b)) (_ : Unit) => (unpack x).value)
      (crossWork n m j b l) := by
  have ha := half_work (n:=n) (b:=b) S.A S.B
  have hb := (read true univ turned).thenDo (half_work (n:=n) (b:=b) S.D S.C)
  rw [zero_add] at hb
  have hc := (ha.pair hb).thenDo (df_op .add (fun _ : Unit => .inl ()) (fun _ => .inr ()))
  apply hc.congr
  intro x _
  exact (unpack x).separation S

end MatrixComplexity.TensorAttention
