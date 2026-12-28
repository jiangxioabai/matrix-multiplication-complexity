import MatrixComplexityLean.HigherReverse
import MatrixComplexityLean.HigherRecover

/-! # Scalarization and the converse via the nonscalar reverse sweep -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

variable {U V W : Space X} {f g : Val X} {t : ℕ}

theorem scalarize (h : Produces (cp (n:=n) (d:=d)) s) :
    Produces (fun (x : Data (PVars n d)) (_ : Unit) => scalar x) (s+n^3) := by
  obtain ⟨U,p,hf⟩ := h
  obtain ⟨W,q,_,hh⟩ := p.replay Plan.start (fun (x : Data (PVars n d)) i => x (.inl i))
    (fun i => Plan.start.coord (.inl i : PVars n d))
  obtain ⟨V,r,_,hv⟩ := q.products (Finset.univ : Finset (Triple n))
    (fun i x => scoreMap x i) (fun i x => x (.inr i)) (fun i => hh _ (hf i))
    (fun i => q.coord _)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,zero_add] at r
  refine ⟨V,r.weaken (le_of_eq (by ring)),fun _ => ?_⟩
  have he := V.sum_mem (t:=Finset.univ) hv
  have hEq : (fun x : Data (PVars n d) => scalar x) =
      ∑ i, (fun x => scoreMap x i) * (fun x => x (.inr i)) := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [hEq]
  exact he

def muCP (n d : ℕ) := mu (cp (n:=n) (d:=d))
def muP (n d : ℕ) := mu (fun (x : Data (PVars n d)) (_ : Unit) => scalar x)

theorem cp_min (n d : ℕ) : Produces (cp (n:=n) (d:=d)) (muCP n d) :=
  (of_df (naive_cp n d)).minimal

theorem scalar_min (n d : ℕ) :
    Produces (fun (x : Data (PVars n d)) (_ : Unit) => scalar x) (muP n d) :=
  (scalarize (cp_min n d)).minimal

theorem cp_to_scalar (n d : ℕ) : muP n d ≤ muCP n d+n^3 := (scalarize (cp_min n d)).bound

theorem scalar_to_cp (n d : ℕ) : muCP n d ≤ 3*muP n d := by
  obtain ⟨U,p,h⟩ := reverse (scalar_min n d)
  let v (x : Data (Tables n d)) : Data (PVars n d) := Sum.elim x 0
  have hv (i : PVars n d) : (fun x => v x i) ∈ sources (Tables n d) := by
    cases i with
    | inl i => exact Plan.start.coord _
    | inr i => exact Plan.start.const _
  obtain ⟨W,q,_,hh⟩ := p.replay Plan.start v hv
  apply Produces.bound
  refine ⟨W,q.weaken (by omega),fun i => ?_⟩
  have he (x) : grad scalar (.inr i) (v x) = cp x i :=
    (scalar_derivative (v x) i).deriv
  exact (show (fun x => grad scalar (.inr i) (v x)) = (fun x => cp x i) from funext he) ▸
    hh _ (h (.inr i))

end Nonscalar

end MatrixComplexity.TensorAttention
