import MatrixComplexityLean.SeedJetTerms

/-! # Choosing integer weights at the first nonzero transverse derivative -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

def weight (a b : ℕ) (i : Idx) := b*(i.1-i.2)+a*i.2
def score (k : ℕ) (i : Idx) := ((k-(i.1-i.2) : ℕ) : ℝ) / ((i.2+1 : ℕ) : ℝ)

theorem score_bound {i : Idx} (hb : 0 < b) (h : score k i ≤ (a:ℝ)/b) :
    b*k ≤ weight a b i + a := by
  rw [score,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hh : (k-(i.1-i.2))*b ≤ a*(i.2+1) := by exact_mod_cast h
  rw [mul_comm _ b,Nat.mul_sub, Nat.mul_add, Nat.mul_one] at hh
  unfold weight
  omega

variable {N : ℕ}

def support (P : Series) (N : ℕ) := (grid N).filter (fun i => coeff P i ≠ 0)

structure Face (P : I → Series) (k N a b : ℕ) : Prop where
  pos : 0 < a
  step : 0 < b
  remainder : b*k ≤ min a b * N
  lower : ∀ j, ∀ i ∈ support (P j) N, b*k ≤ weight a b i + a
  attains : ∃ j, ∃ i ∈ support (P j) N, weight a b i+a=b*k

theorem contact (P : I → Series) (hk : 0 < k) (hn : k ≤ N) (j : I)
    (hl : n < N) (he : coeff (P j) (n,n) ≠ 0) :
    ∃ a b, Face P k N a b := by
  let s := Finset.univ.biUnion fun j => support (P j) N
  have hs (j) (i) (hi : i ∈ support (P j) N) : i ∈ s :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  have hh : (n,n) ∈ s := hs j _ (by simp [support,grid,hl,he])
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image s (score k) ⟨_,hh⟩
  let a := k-(v.1-v.2)
  let b := v.2+1
  have hb : 0 < b := Nat.succ_pos _
  have hlow (i) (hi : i ∈ s) : b*k ≤ weight a b i+a := score_bound hb (hm _ hi)
  have hf : b*k ≤ a*(n+1) := by simpa [weight,Nat.mul_add] using hlow _ hh
  have ha : 0 < a := Nat.pos_of_mul_pos_right ((Nat.mul_pos hb hk).trans_le hf)
  refine ⟨a,b,ha,hb,?_,fun j i hi => hlow _ (hs j i hi),?_⟩
  · rw [min_mul,le_min_iff]
    exact ⟨hf.trans (Nat.mul_le_mul_left a hl),Nat.mul_le_mul_left b hn⟩
  obtain ⟨l,_,hvl⟩ := Finset.mem_biUnion.mp hv
  refine ⟨l,v,hvl,?_⟩
  have hsum : v.1-v.2+a=k := by unfold a at *; omega
  unfold weight
  calc
    _ = b*(v.1-v.2) + a*(v.2+1) := by ring
    _ = b*(v.1-v.2+a) := by change _ + a*b = _; ring
    _ = _ := by rw [hsum]

end Arcs

end MatrixComplexity.LimitedRandomness
