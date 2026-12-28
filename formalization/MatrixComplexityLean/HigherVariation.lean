import MatrixComplexityLean.RidgeGates

/-! # Three independent families of logarithmic variations -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open RidgePrediction

variable [CharZero K] [Fintype X] {U : Set (Data X)} {x₀ : Data X} {A : Chart U K}
  {a₁ : I → Diff K} {b₁ : J → Diff K} {c₁ : L → Diff K}
  {S T : Bank I J L K} {P : Source X n}

def neutral (K : Type) [Field K] [Algebra ℝ K] : Filtered Unit K where
  reg _ := ⊤
  wt _ _ := 0
  mul := by simp
  inv := by simp
  root := by simp
  real := by simp
  real_wt := by simp

def mixed (a : I → Diff K) (b : J → Diff K) (c : L → Diff K) : Frame I J L K :=
  ⟨a,b,c,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩

abbrev Twist (A : Chart U K) (x₀ : Data X) (d : Diff K) :=
  ∃ θ : Scalar X →ₗ[ℚ] ℝ, Variation A x₀ θ d

structure Twists (A : Chart U K) (x₀ : Data X)
    (a : I → Diff K) (b : J → Diff K) (c : L → Diff K) : Prop where
  first : ∀ i, Twist A x₀ (a i)
  second : ∀ j, Twist A x₀ (b j)
  third : ∀ l, Twist A x₀ (c l)

theorem Twist.fixed {d : Diff K} (h : Twist A x₀ d) (j) :
    d (A.val (fun x => x j)) = 0 := h.choose_spec.input j

theorem Twist.second {d : Diff K} (h : Twist A x₀ d) (e : Diff K)
    {f : Scalar X} (hf : On U f) :
    e (d (A.val (fun x => Real.exp (f x))) / A.val (fun x => Real.exp (f x))) =
      e (d (A.val f)) := by
  obtain ⟨θ,h⟩ := h
  have ht := h.rule f hf
  rw [Chart.defect,sub_eq_iff_eq_add] at ht
  rw [ht,map_add,e.map_algebraMap,zero_add]

theorem Twists.rule (h : Twists A x₀ a₁ b₁ c₁) {f : Scalar X} (hf : On U f) :
    (mixed a₁ b₁ c₁).logCross (A.val (fun x => Real.exp (f x))) =
      (mixed a₁ b₁ c₁).cross (A.val f) := by
  ext <;> simp [mixed,Frame.logCross,Frame.cross,
    fun j e => (h.second j).second e hf,fun l e => (h.third l).second e hf]

theorem Twists.input (h : Twists A x₀ a₁ b₁ c₁) (i : X) :
    (neutral K).Ready (mixed a₁ b₁ c₁) S (A.val (fun x => x i)) := by
  apply Filtered.Plain.ready
  constructor
  · ext <;> simp [Frame.cross,mixed,fun j => (h.second j).fixed i,fun l => (h.third l).fixed i]
  · simp [neutral]

def Recorded (A : Chart U K) (F : Frame I J L K) (S : Bank I J L K)
    (P : Source X n) : Prop := ∀ i, (neutral K).Ready F S (A.val (wire P i))

theorem Recorded.push {F : Frame I J L K} (h : Recorded A F S P)
    {g : Instruction X n} (hs : S ⊆ T)
    (hn : (neutral K).Ready F T (A.val (wire (P.push g) 0))) :
    Recorded A F T (P.push g) := Fin.cases hn (fun i => (h i).mono hs)

end MatrixComplexity.TensorAttention
