import MatrixComplexityLean.TrafficStar

/-! # The three-wire inequality for a rectangular matrix tensor -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {r : Arms} {G c : ℕ} [Field K]

theorem Price.bundle_value (φ : Price K r) (G u v w : ℕ) :
    φ.val (plain (bundle K G u v w)) =
    G * (wireCost r u (r.x+r.z) * (wireCost r v (r.x+r.y) * wireCost r w (r.y+r.z))) := by
  let x : Array4 K (Fin u) Unit (Fin u) Unit := fun i _ k _ => same K i k
  let y : Array4 K (Fin v) (Fin v) Unit Unit := fun i j _ _ => same K i j
  let z : Array4 K Unit (Fin w) (Fin w) Unit := fun _ j k _ => same K j k
  let a : Site G u v ≃ Fin G × Fin u × Fin v × Unit :=
    ⟨fun i => (i.1,i.2.1,i.2.2,()),fun i => (i.1,i.2.1,i.2.2.1),fun _ => rfl,fun _ => rfl⟩
  let b : Site G v w ≃ Fin G × Unit × Fin v × Fin w :=
    ⟨fun i => (i.1,(),i.2.1,i.2.2),fun i => (i.1,i.2.2),fun _ => rfl,fun _ => rfl⟩
  let c : Site G u w ≃ Fin G × Fin u × Unit × Fin w :=
    ⟨fun i => (i.1,i.2.1,(),i.2.2),fun i => (i.1,i.2.1,i.2.2.2),fun _ => rfl,fun _ => rfl⟩
  let d : Unit ≃ Unit × Unit × Unit × Unit := ⟨fun _ => ((),(),(),()),fun _ => (),fun _ => rfl,fun _ => rfl⟩
  have h := φ.reindex (product (label K G) (product x (product y z))) a b c d
  rw [φ.prod,φ.prod,φ.prod,φ.common] at h
  unfold x y z at h
  rw [φ.ax,φ.ab,φ.bx] at h
  refine Eq.trans (congrArg φ.val ?_) h
  funext i j k o
  simp [a,b,c,d,product,plain,label,same,bundle,ite_and,ite_mul]
  split_ifs <;> rfl

/-- Theorem 3.2 in exponentiated form, also for rectangular direct sums. -/
theorem tripod (spec : SpectralPlacement) (h : Cover a b c (bundle ℝ G u v w) p) (r : Arms) :
    G * (wireCost r u (r.x+r.z) * (wireCost r v (r.x+r.y) * wireCost r w (r.y+r.z))) ≤
      p * (wireCost r a r.x * (wireCost r b r.y * wireCost r c r.z)) := by
  obtain ⟨K,hK,hf,h⟩ := specialize h
  obtain ⟨φ⟩ := spec K r
  rw [← φ.bundle_value]
  exact h.price φ

def equalArms : Arms := ⟨1,1,1,one_pos,one_pos,one_pos⟩

theorem square_tripod (spec : SpectralPlacement)
    (h : Cover a a a (bundle ℝ G n n n) p) (hn : 0 < n) (ha : 0 < a) :
    (G:ℝ) * (n:ℝ)^((9:ℝ)/4) ≤ p * (a:ℝ)^((9:ℝ)/8) := by
  have ht := tripod spec h equalArms
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  norm_num [wireCost,equalArms,Arms.scale,← Real.rpow_add hn',← Real.rpow_add ha'] at ht ⊢
  exact ht

theorem square_finite (spec : SpectralPlacement) {U : Set (Data (Raw n n n))}
    (ho : IsOpen U) (hu : U.Nonempty) (hn : 0 < n) (hm : 0 < M) (h : ComputesIO (mm n n n M U) T) :
    (n:ℝ)^((9:ℝ)/4) / (2*M:ℝ)^((9:ℝ)/8) ≤ 1 + (T:ℝ)/M := by
  obtain ⟨p,hp,h⟩ := mm_cover ho hu hm h
  have hi := square_tripod spec h hn (by positivity)
  push_cast at hi
  rw [one_mul] at hi
  apply (div_le_iff₀ (by positivity)).mpr
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,one_mul,sub_le_iff_le_add]
  exact_mod_cast hp

end MatrixComplexity.Communication
