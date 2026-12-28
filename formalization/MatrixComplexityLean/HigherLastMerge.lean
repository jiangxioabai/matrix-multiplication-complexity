import MatrixComplexityLean.HigherNetwork

/-! # A grouped decomposition at the lowest common ancestor of the input sockets -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule
variable {r w : ℕ} {S T : Set Socket} {f : NetworkFn n d I} {g : NetworkFn n d J}

theorem linear_terms (L : Data (Fin r) →ₗ[ℝ] Data (Triple n)) (x : Data (Fin r)) (z : Triple n) :
    L x z = ∑ i, x i * L (Pi.single i 1) z := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : Data (Fin r)) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hx,map_sum,Finset.sum_apply]
  simp [map_smul]

variable [NeZero n] [NeZero d]

theorem last_merge (s : Socket) (hf : Execution n d w {s} f) (hg : Execution n d w T g)
    (hs : s ∉ T) (u : Fin r → I) (v : Fin r → J) (L : Data (Fin r) →ₗ[ℝ] Data (Triple n))
    (h : ∀ x, L (productsAt u v (f (basisInputs x)) (g (basisInputs x))) = tensor x) :
    rectRank n d (n*n) ≤ r := by
  let a₀ : Row n d := (0,0)
  let A (i : Fin r) (a : Row n d) := f (basisInputs (toSample s a (a₀,a₀))) (u i)
  let B (i : Fin r) (b : Double n d) := g (basisInputs (toSample s a₀ b)) (v i)
  apply grouping_lower s
  refine ⟨A,B,fun i z => L (Pi.single i 1) (orient s z),?_⟩
  intro a b z
  have ha : EqOn (toSample s a b) (toSample s a (a₀,a₀)) {s} := by
    intro x hx
    obtain rfl := mem_singleton_iff.mp hx
    cases x <;> rfl
  have hb : EqOn (toSample s a b) (toSample s a₀ b) T := by
    intro x hx
    have he : x ≠ s := ne_of_mem_of_not_mem hx hs
    cases s <;> cases x <;> first | rfl | contradiction
  rw [grouped,← h,linear_terms,hf.depends ha,hg.depends hb]
  rfl

theorem vacant (hg : Execution n d w T g) (hd : Disjoint S T) (hs : S = univ)
    (x y : Sample n d) : g (basisInputs x) = g (basisInputs y) := by
  apply hg.depends
  intro i hi
  exact (Set.disjoint_right.mp hd hi (by rw [hs]; trivial)).elim

theorem network_bound (h : Execution n d w S f) (hs : S = univ)
    (L : Data I →ₗ[ℝ] Data (Triple n)) (he : ∀ x, L (f (basisInputs x)) = tensor x) :
    rectRank n d (n*n) ≤ w := by
  induction h with
  | fixed =>
    have hh : Socket.q ∈ (∅ : Set Socket) := by rw [hs]; trivial
    exact hh.elim
  | read a =>
    have h₁ : Socket.q ∈ ({a} : Set Socket) := by rw [hs]; trivial
    have h₂ : Socket.k ∈ ({a} : Set Socket) := by rw [hs]; trivial
    simp at h₁ h₂
    grind
  | @merge I J K S T f g r u v A hf hg hd hw ih ig =>
    dsimp only at he
    let x₀ : Sample n d := fun _ => (0,0)
    by_cases h₁ : S = univ
    · apply ih h₁ ((L.comp A).comp (freeze u v (g (basisInputs x₀))))
      intro x
      specialize he x
      rw [vacant hg hd h₁ x x₀] at he
      exact he
    by_cases h₂ : T = univ
    · apply ig h₂ ((L.comp A).comp (freeze v u (f (basisInputs x₀))))
      intro x
      specialize he x
      rw [vacant hf hd.symm h₂ x x₀,commute_product] at he
      exact he
    apply le_trans _ hw
    rcases split_sockets hs hd h₁ h₂ with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact last_merge a hf hg (Set.disjoint_left.mp hd (mem_singleton _)) u v (L.comp A) he
    · apply last_merge a hg hf (Set.disjoint_right.mp hd (mem_singleton _)) v u (L.comp A)
      intro x
      rw [commute_product]
      exact he x

theorem proposition_5_2_network (h : Execution n d w univ cp) :
    rectRank n d (n*n) ≤ w :=
  network_bound h rfl LinearMap.id coefficient

end MatrixComplexity.TensorAttention
