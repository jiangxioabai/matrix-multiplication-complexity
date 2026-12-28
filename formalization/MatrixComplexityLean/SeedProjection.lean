import MatrixComplexityLean.SeedLimits

/-! # The projected product theorem for independent linear measurements -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]

def Projected (D : Type) [Fintype D] (W : Submodule F (Mat F P Q)) (r : ℕ) :=
  Bound (D:=D) (F:=F) (P:=P) (Q:=Q) univ univ W r

theorem projected {W : Submodule F (Mat F P Q)} (h : Projected D W r)
    (hd : 0 < Fintype.card D) (hh : 0 < m) (hw : m ≤ Module.finrank F W) :
    phi (Fintype.card P) (Fintype.card D) (Fintype.card Q) m ≤ r := by
  obtain ⟨w⟩ := has_weights P D Q
  have ht := degenerate (F:=F) (U:=⊤) (V:=⊤) (W:=W) w h
  rw [all_pivots,all_pivots] at ht
  have hb : Board F D (pivots W w.c) r :=
    ht.use id id (by simp) (by simp)
  have hm := hw.trans (pivots_size W w.c)
  have hc := (hh.trans_le hm).trans_le (Finset.card_le_univ _)
  rw [Fintype.card_prod] at hc
  refine (phi_mono ?_ (by exact_mod_cast hd) ?_ (by exact_mod_cast hh)
    (by exact_mod_cast hm)).trans (hb.price (hh.trans_le hm) hd)
  · exact_mod_cast Nat.pos_of_mul_pos_right hc
  · exact_mod_cast Nat.pos_of_mul_pos_left hc

def coordMap [Fintype I] (M : I → Mat F P Q) : Mat F P Q →ₗ[F] (I → F) where
  toFun z i := ∑ t, z t * M i t
  map_add' f g := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a f := by ext; simp [mul_assoc,Finset.mul_sum]

theorem projected_product [Fintype I] (M : I → Mat F P Q) (hs : Function.Surjective (coordMap M))
    (hd : 0 < Fintype.card D) (hi : 0 < Fintype.card I)
    (h : BR (fun (f : Mat F P D) (g : Mat F D Q) (i : I) => coordMap M (mulM f g) i) r) :
    phi (Fintype.card P) (Fintype.card D) (Fintype.card Q) (Fintype.card I) ≤ r := by
  let L : (I → F) →ₗ[F] Mat F P Q :=
    ⟨⟨fun a => ∑ i, a i • M i,by intro a b; simp [add_smul,Finset.sum_add_distrib]⟩,
      by intro a b; simp [mul_smul,Finset.smul_sum]⟩
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    funext i
    obtain ⟨z,hz⟩ := hs (unitV F i)
    have hv : ∑ j, a j * coordMap M z j = ∑ t, z t * L a t := by
      simp only [coordMap,L,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simpa [hz,ha,mul_ite] using hv
  refine projected (W:=LinearMap.range L) ?_ hd hi (by simpa [LinearMap.finrank_range_of_inj hinj])
  choose w hw using fun e : LinearMap.range L => e.property
  have hb := h.cycle.cycle.mix (fun _ i => i) w
  let U := (Set.univ : Set (Mat F P D))
  let V := (Set.univ : Set (Mat F D Q))
  have ht := hb.cycle.pull (fun f : U => f.val) (fun g : V => g.val) id
  unfold Projected Bound
  convert ht using 1
  funext f g z
  conv_lhs =>
    rw [← hw z]
    change triple f.val g.val (∑ i, w z i • M i)
    rw [triple_sum'']
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (triple_eq _ _ _)

end MatrixComplexity.LimitedRandomness
