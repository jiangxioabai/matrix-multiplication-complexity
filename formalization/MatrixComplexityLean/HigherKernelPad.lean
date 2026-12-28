import MatrixComplexityLean.HigherKernelWork
import MatrixComplexityLean.RidgeInvert

/-! # Wiring the boundary kernels and the two value vectors -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


abbrev Edges (n : ℕ) := Pair n ⊕ Pair n ⊕ Pair n
abbrev Full (n : ℕ) := Edges n ⊕ Fin n ⊕ Fin n

def dataOf (A B C : Mat n n) (v w : Data (Fin n)) : Data (Full n) :=
  Sum.elim (Sum.elim (fun p => A p.1 p.2) (Sum.elim (fun p => B p.1 p.2) (fun p => C p.1 p.2)))
    (Sum.elim v w)

def expanded (x : Data (Input (m+1) d)) :=
  dataOf (kernelA (Q x) (K₁ x) (K₂ x)) (kernelB (K₁ x) (K₂ x))
    (kernelC (Q x) (K₁ x) (K₂ x)) (values x) (weights x)

def pad (x : Data (Input (m+1) d ⊕ Gens m)) : Data (Full (m+1)) :=
  dataOf (Matrix.of fun i => Fin.cons 1 fun j => x (.inr (.inl (i,j))))
    (Matrix.of (Fin.cons (fun _ => 1) fun j => Fin.cons 1 fun k => x (.inr (.inr (.inl (j,k))))))
    (Matrix.of (Fin.cons (fun _ => 1) fun k i => x (.inr (.inr (.inr (i,k))))))
    (values (n:=m+1) (d:=d) (x ∘ Sum.inl)) (weights (n:=m+1) (d:=d) (x ∘ Sum.inl))

theorem df_pad (m d : ℕ) : DF (pad (m:=m) (d:=d)) 0 := by
  apply RidgePrediction.hardwire
  rintro ((⟨i,j⟩|⟨j,k⟩|⟨k,i⟩)|i|i)
  · cases j using Fin.cases with
    | zero => exact Or.inl ⟨1,fun _ => rfl⟩
    | succ j => exact Or.inr ⟨.inr (.inl (i,j)),fun _ => rfl⟩
  · cases j using Fin.cases with
    | zero => exact Or.inl ⟨1,fun _ => rfl⟩
    | succ j =>
      cases k using Fin.cases with
      | zero => exact Or.inl ⟨1,fun _ => rfl⟩
      | succ k => exact Or.inr ⟨.inr (.inr (.inl (j,k))),fun _ => rfl⟩
  · cases k using Fin.cases with
    | zero => exact Or.inl ⟨1,fun _ => rfl⟩
    | succ k => exact Or.inr ⟨.inr (.inr (.inr (i,k))),fun _ => rfl⟩
  · exact Or.inr ⟨.inl (.inr (.inl i)),fun _ => rfl⟩
  · exact Or.inr ⟨.inl (.inr (.inr i)),fun _ => rfl⟩

theorem expanded_work (m d : ℕ) :
    Budget univ (expanded (m:=m) (d:=d)) (edgeWork (m+1) d) (need .strassen (m+1)) := by
  apply ((gen_exp m d).keepInputs.thenDF (df_pad m d)).congr
  rintro x ((⟨i,j⟩|⟨j,k⟩|⟨k,i⟩)|i|i)
  · cases j using Fin.cases
    · simp [pad,dataOf,expanded]
    · rfl
  · cases j using Fin.cases
    · simp [pad,dataOf,expanded]
    · cases k using Fin.cases
      · simp [pad,dataOf,expanded]
      · rfl
  · cases k using Fin.cases
    · simp [pad,dataOf,expanded]
    · rfl
  · rfl
  · rfl

end MatrixComplexity.TensorAttention
