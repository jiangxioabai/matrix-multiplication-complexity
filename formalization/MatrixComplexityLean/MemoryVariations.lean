import MatrixComplexityLean.MemoryModel
import MatrixComplexityLean.DifferentialObservations

/-! # Lifting storage and propagating algebraic variations through a backward pass -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Functional PreprocessedAttention

variable {X I J : Type} [Fintype X] [Fintype I] {s : ℕ}

def observe (p : J → Scalar X) : Observer X →ₗ[ℝ] Data J where
  toFun θ j := θ (center (p j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diffs (o : Output n) : Scalar (Arg n d) :=
  fun x => delta (raw x) o.1 o.2.succ

def readPorts (P : Program I s) (ρ : Data X → Data I) (u : J → Fin s) (j : J) : Scalar X :=
  fun x => P.eval (ρ x) (u j)

theorem propagated {ρ : Data X → Data I} (P : Program I s)
    (hr : ∀ x, P.StandardRegularAt (ρ x)) (ha : ∀ i, On univ (fun x => ρ x i)) :
    ∀ u, On univ (fun x => P.eval (ρ x) u) := by
  intro u x hx
  have hρ : AnalyticAt ℝ ρ x := analyticAt_pi_iff.mpr (fun i => ha i x hx)
  exact (P.analyticAt_eval (ρ x) (hr x) u).comp hρ

theorem trace_ports (P : Program I s) (ρ : Data X → Data I)
    (hr : ∀ x, P.StandardRegularAt (ρ x)) :
    ∃ u : Fin (transCount P) → Fin s, ∀ (K : Type) [Field K] [Algebra ℝ K]
      (A : Chart (univ : Set (Data X)) K) (D : Derivation ℝ K K) (θ : Observer X),
      Variation A 0 θ D → observe (readPorts P ρ u) θ = 0 →
      ∀ dx : Data X → Data I, (∀ i, Moves A D (fun x => ρ x i) (fun x => dx x i)) →
        ∀ v, Moves A D (fun x => P.eval (ρ x) v)
          (fun x => (P.differentialTape (ρ x)).tangents (dx x) v) := by
  obtain ⟨S,rfl⟩ := exists_source_of_standardRegularAt P (ρ 0) (hr 0)
  let e := finCongr (transCount_source S)
  refine ⟨fun i => (expLogTracePorts S).get (e i),?_⟩
  intro K _ _ A D θ h hv dx hi
  refine h.tangent S ρ dx hi (fun x _ => hr x)
    (propagated S.toProgram hr (fun i => (hi i).onDom)) ?_
  intro v hm
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
  obtain ⟨i,rfl⟩ := e.surjective j
  exact congrFun hv i

variable {K : Type} [Field K] [Algebra ℝ K]
  {A : Chart (univ : Set (Data (Arg n d))) K} {D : Derivation ℝ K K} {θ : Observer (Arg n d)}

theorem saved_variation (P : Protocol n d q) (h : Variation A 0 θ D) :
    ∃ y : Data (Arg n d) → Data (Fin q),
      (∀ x z, raw x = raw z → y x = y z) ∧
      ∀ i, Moves A D (fun x => P.graph x i) (fun x => Sum.elim (0 : Data (Arg n d)) (y x) i) := by
  have aux (Q : Program (Raw n d) P.save.length)
      (hr : ∀ x, Q.StandardRegularAt x) :
      ∀ k, ∃ g, Moves A D (fun x => Q.eval (raw x) (P.save.port k)) g ∧
        ∀ x z, raw x = raw z → g x = g z := by
    obtain ⟨S,rfl⟩ := exists_source_of_standardRegularAt Q 0 (hr 0)
    intro k
    exact h.source_change S raw (fun i => h.coord (.inl i)) (fun x _ => hr (raw x))
      (propagated (ρ := raw) _ (fun x => hr (raw x)) (fun i => on_input (X := Arg n d) (.inl i))) _
  choose g hg he using aux P.save.program P.forward
  refine ⟨fun x k => g k x,fun x z e => funext (fun k => he k _ _ e),?_⟩
  rintro (i|k)
  · exact (h.coord i).move
  · exact hg k

theorem diff_fixed (h : Variation A 0 θ D) (i j : Row n) :
    Fixed A D (fun x => delta (raw x) i j) := by
  have hf (l : Row n) : Fixed A D (fun x => score (raw x) i l) :=
    Fixed.total (p := fun (k : Fin d) (x : Data (Arg n d)) => x (.inl (.inl (i,k))) * x (.inl (.inr (k,l))))
      (fun _ => (h.coord _).mul (h.coord _))
  exact (hf j).sub (hf 0)

def changeWeight (θ : Observer (Arg n d)) (i j : Row n) : Scalar (Arg n d) :=
  fun x => θ (center fun z => delta (raw z) i j) * weight (raw x) i j

def changeNorm (θ : Observer (Arg n d)) (i : Row n) : Scalar (Arg n d) :=
  fun x => ∑ j, changeWeight θ i j x

def changeProb (θ : Observer (Arg n d)) (i j : Row n) : Scalar (Arg n d) :=
  fun x => (changeWeight θ i j x * normRow (raw x) i - weight (raw x) i j * changeNorm θ i x) /
    (normRow (raw x) i * normRow (raw x) i)

def changeBack (θ : Observer (Arg n d)) (j : Row n) : Scalar (Arg n d) :=
  fun x => ∑ i : Row n, x (.inr i) * changeProb θ i j x

theorem back_moves (h : Variation A 0 θ D) (j : Row n) :
    Moves A D (fun x => back x j) (changeBack θ j) := by
  have hw (i l : Row n) : Moves A D (fun x => weight (raw x) i l) (changeWeight θ i l) :=
    h.exp (diff_fixed h i l)
  have hn (i : Row n) : Moves A D (fun x => normRow (raw x) i) (changeNorm θ i) :=
    Moves.total (p := fun l x => weight (raw x) i l) (q := changeWeight θ i) (hw i)
  exact Moves.total (p := fun i x => x (.inr i) * prob (raw x) i j)
    (q := fun i x => x (.inr i) * changeProb θ i j x)
    (fun i => ((hw i j).div (hn i) univ_nonempty (fun x _ => (pos_norm _ _).ne')).mul_left
      (h.coord _))

theorem recover_change (θ : Observer (Arg n d)) (o : Output n) :
    (↑(n+1) : ℝ) * (changeBack θ o.2.succ (test d o.1) - changeBack θ 0 (test d o.1)) =
      observe diffs θ o := by
  have hf (j : Row n) : changeBack θ j (test d o.1) = changeProb θ o.1 j (test d o.1) := by
    unfold changeBack
    simp only [test,Sum.elim_inr,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true]
  have e : center (fun z : Data (Arg n d) => delta (raw z) o.1 0) = 0 := by
    funext z
    rw [Functional.center,shift_apply (mem_univ z)]
    simp [delta]
  rw [hf,hf]
  simp only [changeProb,changeWeight,raw_test,weight_zero,norm_zero,e,map_zero]
  change _ = θ (center fun z => delta (raw z) o.1 o.2.succ)
  have hn : (↑(n+1) : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

end MatrixComplexity.MemoryRecomputationAttention
