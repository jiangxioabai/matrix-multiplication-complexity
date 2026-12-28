import MatrixComplexityLean.TrafficAccess
import MatrixComplexityLean.PrecisionRow
import MatrixComplexityLean.CircuitMatrixProducts

/-! # Polarization at an arbitrary regular matrix input -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

abbrev Site (G u v : ℕ) := Fin G × Rows u v
abbrev Copies (G u v w : ℕ) := Site G u v × Site G v w × Site G u w

def bundle (K : Type) [Zero K] [One K] (G u v w : ℕ) (e : Copies G u v w) : K :=
  if e.1.1 = e.2.1.1 ∧ e.1.1 = e.2.2.1 ∧ e.1.2.1 = e.2.2.2.1 ∧
      e.1.2.2 = e.2.1.2.1 ∧ e.2.1.2.2 = e.2.2.2.2 then 1 else 0

abbrev Raw (u v w : ℕ) := ProductIn (Fin u) (Fin v) (Fin w)
def mm (u v w M : ℕ) (U : Set (Data (Raw u v w)) := univ) : Task (Raw u v w) (Rows u w) :=
  ⟨M,U,matrixMap _ _ _⟩
def attention (n d M : ℕ) : Task (Inputs n d) (Fin n) :=
  ⟨M,univ,AttentionPrecision.att⟩
def atPoint (x : Data X) : Frame X X := ⟨x,id,fun _ _ => rfl⟩
def spike (i : X) : Data X := fun j => if i=j then 1 else 0

theorem dot_layer [Fintype I] (π : Frame X Y) (f g : I → X) :
    component π 2 (fun z => ∑ i, z (f i) * z (g i)) =
      fun z => ∑ i, π.variation z (f i) * π.variation z (g i) := by
  change component π 2 (fun x => ∑ i, (coord (f i) * coord (g i)) x) = _
  rw [component_sum π 2 (fun i => coord (f i) * coord (g i)) (fun i z =>
    ((has_coord (A₂:=⊤) (A₃:=⊤) π (f i)).analytic z).mul
      ((has_coord (A₂:=⊤) (A₃:=⊤) π (g i)).analytic z))]
  simp_rw [coord_product]
  funext z
  rw [Finset.sum_apply]

theorem units (a b : Fin 1) : a = b := Subsingleton.elim _ _

theorem impulse {i i' : Fin u} {j j' : Fin v} {k k' : Fin w} :
    (∑ r : Fin v, (if i=i' ∧ j=r then (1:ℝ) else 0) *
      (if j'=r ∧ k=k' then 1 else 0)) = if i=i' ∧ j=j' ∧ k=k' then 1 else 0 := by
  by_cases hi : i=i' <;> by_cases hk : k=k' <;>
    simp [hi,hk,ite_mul,eq_comm]

theorem mm_cover {U : Set (Data (Raw u v w))} (ho : IsOpen U) (hu : U.Nonempty)
    (hm : 0 < M) (h : ComputesIO (mm u v w M U) T) :
    ∃ p, p*M ≤ T+M ∧ Cover (2*M) (2*M) (2*M) (bundle ℝ 1 u v w) p := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨p,H,L,D,hp,hB,hf⟩ := certificate h (atPoint x) hm ho hx
  refine ⟨p,hp,?_⟩
  let f (k : Site 1 u w) := component (atPoint x) 2 (fun z => matrixMap (Fin u) (Fin v) (Fin w) z k.2)
  let a (i : Site 1 u v) := spike (X:=Raw u v w) (.inl i.2)
  let b (j : Site 1 v w) := spike (X:=Raw u v w) (.inr j.2)
  have he : recover a b f = bundle ℝ 1 u v w := by
    funext e
    rcases e with ⟨⟨g,i,j⟩,⟨h,j',k⟩,l,i',k'⟩
    obtain rfl := units g h
    obtain rfl := units g l
    simp only [recover,pairPart,f,matrixMap,dot_layer,atPoint,id_eq,a,b,Pi.add_apply,spike,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte,Prod.mk.injEq,add_zero,zero_add,
      mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,bundle,eq_self,true_and]
    exact impulse
  rw [← he]
  exact hB.retained a b (fun k => (hf k.2).two)

end MatrixComplexity.Communication
