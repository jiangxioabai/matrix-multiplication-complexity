import MatrixComplexityLean.SeedDrive
import MatrixComplexityLean.SeedLively

/-! # The endpoint forced by visibility in all complementary directions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Singular

open Geometry

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}
open Arcs
variable {e : ℝ → Zed p q → ℝ} {v : Zed p q → K}
variable {U V : Set (XY p d q → ℝ)} {W : SpaceV (Zed p q)}

theorem every_mask (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hn : normalized S) (hd : 0 < d) (hm : m ≤ 2*d)
    (h : ∀ A, Regular (records S A) U) (hp : ∀ x ∈ U, holds S x)
    (hv : V ⊆ U) (ho : IsOpen V) (hne : V.Nonempty)
    (y : Finset (Fin m) → Zed p q → ℝ)
    (hy : ∀ A, y A ∈ perp (candidate (total (records S A) U)))
    (hl : ∀ x ∈ V, ∀ A, Live (probes S x) (y A)) :
    m = 2*d ∧ ∀ x ∈ U, room S x 2 := by
  let C := S.vars ∪ (Finset.univ.biUnion fun A => Finset.univ.image (y A))
  have hc (A j) : y A j ∈ C := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨A,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  obtain ⟨u,hu,w,_,K,hK,_,⟨b⟩⟩ := hardy C V (univ : Set (Unit → ℝ))
    ho hne isOpen_univ univ_nonempty
  have ph := hp u (hv hu)
  have ht : ∀ᶠ x in 𝓝 u, holds S x :=
    (eventually_mem_set.mpr (ho.mem_nhds hu)).mono fun x hx => hp x (hv hx)
  have hg : S.valid ι realOps (translate u 0) := by rw [at_graph]; exact ph.1
  obtain ⟨e,k,hb,hk,hs,he⟩ := simultaneous (probes S u) y (analytic_test S u hg)
    (fun i => by simp [probes,at_graph,ph.2]) (hl u hu) Finset.univ

  obtain ⟨r,hr,⟨s⟩⟩ := drive b Finset.subset_union_left ht hc hb hs
  apply r.all_tests top hn s hd hm (hv hu) h hp y hy
  intro A
  obtain ⟨j,hj⟩ := he A (Finset.mem_univ _)
  have hτ : ∀ᶠ t in puncture, b.L.read t b.t=t := by simpa using b.time
  exact ⟨j,fun hf => hj ((scale_rule k hτ (r.read_response hr (y A) j)).mp hf)⟩

end Singular

end MatrixComplexity.LimitedRandomness
