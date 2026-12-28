import MatrixComplexityLean.SeedWeights
import MatrixComplexityLean.SeedBoard

/-! # A common coordinate degeneration for all three spaces -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]

theorem triple_tilt (w : Weights P D Q) {t : ℝ} (ht : 0 < t)
    (f : Mat F P D) (g : Mat F D Q) (u : Mat F P Q) :
    triple (tilt w.a t f) (tilt w.b t g) (tilt w.c t u) = triple f g u := by
  have hn := RCLike.ofReal_ne_zero (K:=F) |>.mpr ht.ne'
  unfold triple
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  unfold tilt
  have he : (t:F)^w.a (i,k)*(t:F)^w.b (k,j)*(t:F)^w.c (i,j) = 1 := by
    rw [← zpow_add₀ hn,← zpow_add₀ hn,w.cancel,zpow_zero]
  linear_combination f (i,k) * g (k,j) * u (i,j) * he

def Coord (F : Type) [RCLike F] (S : Finset (P×D)) (T : Finset (D×Q)) (E : Finset (P×Q))
    (r : ℕ) :=
  BR (fun (a : S) (b : T) (e : E) => triple (unitV F a.val) (unitV F b.val)
    (unitV F e.val)) r

variable {U : Submodule F (Mat F P D)} {V : Submodule F (Mat F D Q)}
  {W : Submodule F (Mat F P Q)}

theorem degenerate (w : Weights P D Q) (h : Bound (F:=F) (P:=P) (D:=D) (Q:=Q) U V W r) :
    Coord F (pivots U w.a) (pivots V w.b) (pivots W w.c) r := by
  choose f hf using fun i : pivots U w.a => converging w.ha i
  choose g hg using fun i : pivots V w.b => converging w.hb i
  choose z hz using fun i : pivots W w.c => converging w.hc i
  let T (t : ℝ) (i : pivots U w.a) (j : pivots V w.b) (k : pivots W w.c) :=
    triple (tilt w.a t (f i t).val) (tilt w.b t (g j t).val) (tilt w.c t (z k t).val)
  apply BR.stable (l:=𝓝[>] (0:ℝ)) (U:=T)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have he : 0 < t := ht
    simpa only [T,triple_tilt w he] using BR.pull h (fun i => f i t) (fun i => g i t) (fun i => z i t)
  · intro i j k
    simp only [T,triple]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      tendsto_finsetSum _ fun c _ => ?_
    exact ((tendsto_pi_nhds.mp (hf i) (a,c)).mul (tendsto_pi_nhds.mp (hg j) (c,b))).mul
      (tendsto_pi_nhds.mp (hz k) (a,b))

theorem expand_units {S : Finset I} (f : I → F) (h : ∀ i ∉ S, f i = 0) :
    ∑ i : S, f i • unitV F i.val = f := by
  funext i
  by_cases hi : i ∈ S
  · rw [Finset.sum_apply,Finset.sum_eq_single (⟨i,hi⟩:S)]
    · simp
    · intro j _ hj
      have hn : j.val ≠ i := fun he => hj (Subtype.ext he)
      simp [hn]
    · simp
  · rw [Finset.sum_apply,h i hi]
    exact Finset.sum_eq_zero fun j _ => by
      have hn : j.val ≠ i := by rintro rfl; exact hi j.property
      simp [hn]

variable {S : Finset (P×D)} {T : Finset (D×Q)} {E : Finset (P×Q)}

theorem Coord.use (h : Coord F S T E r) (f : A → Mat F P D) (g : B → Mat F D Q)
    (hf : ∀ x i, i ∉ S → f x i = 0) (hg : ∀ y i, i ∉ T → g y i = 0) :
    BR (fun x y (e : E) => ∑ k, f x (e.val.1,k) * g y (k,e.val.2)) r := by
  have h0 := ((BR.mix h (fun _ i => i) (fun x (i:S) => f x i.val)).cycle.mix
    (fun _ i => i) (fun y (i:T) => g y i.val)).cycle.cycle
  convert h0 using 1
  funext x y e
  conv_lhs =>
    rw [← triple_unit,← expand_units (f x) (hf x),← expand_units (g y) (hg y),triple_sum']
    simp only [triple_sum]

end MatrixComplexity.LimitedRandomness
