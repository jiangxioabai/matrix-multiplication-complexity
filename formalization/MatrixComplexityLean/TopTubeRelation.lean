import MatrixComplexityLean.TopDefinableBarrier

/-! # The family of regular tilted critical points near a bilinear graph -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

open FirstOrder Tame ReverseCompiler
open scoped ContDiff
variable {M : Language.{0,0}} [M.Structure ℝ] {Z : Type}


abbrev TubeVars (I J L X : Type) := BlockVars I J (L ⊕ X)

def offset (speed : Data X) (t : ℝ) (a : Data X) := t • speed + (t*t) • a

def shifted (w : X → Wire (A ⊕ L)) (speed : Data X)
    (u : Data A) (t : ℝ) (a : Data X) (z : Data L) :=
  Wire.encode w u z + offset speed t a

theorem shifted_cont (w : X → Wire (A ⊕ L)) (speed : Data X)
    (u : Data A) (t : ℝ) (a : Data X) :
    Continuous (shifted w speed u t a) :=
  ((Wire.encode_continuous w).comp (continuous_const.prodMk continuous_id)).add continuous_const

def tubeRel (T : Tensor I J L) (w : X → Wire (Triple I J L)) (speed : Data X)
    (P : ArithmeticPath X) (p : Data (TubeVars I J L X)) (z : Data L) :=
  let u := p ∘ Sum.inl
  let t := p (.inr (.inr ()))
  let a := fun i => p (.inr (.inl (.inr i)))
  let v := fun j => p (.inr (.inl (.inl j)))
  let f := shifted w speed u t a
  dist z (joinedValue T u) ≤ 4*t ∧ Safe P (f z) ∧
    IsLocalMin (fun y => barrier P (f y) - ReverseChain.dot v y) z

theorem shifted_form (F : ExpField M) (w : X → Wire (A ⊕ L)) (speed : Data X)
    {u : Data Z → Data A} {t : Data Z → ℝ} {a : Data Z → Data X} {z : Data Z → Data L}
    (hu : DefinableMap M univ u) (ht : DefinableFun M univ t)
    (ha : DefinableMap M univ a) (hz : DefinableMap M univ z) :
    DefinableMap M univ fun q => shifted w speed (u q) (t q) (a q) (z q) := by
  intro i
  have he : DefinableFun M univ fun q => Wire.encode w (u q) (z q) i := by
    unfold Wire.encode
    rcases w i with c | (j|j) | (j|j)
    · exact M.definableFun_const _ (mem_univ _)
    · exact hu _
    · exact hz _
    · simpa only [zero_sub,Wire.read,Sum.elim_inl,Sum.elim_inr] using definable_binary_comp (f := (· - ·)) F.ops.sub
        (M.definableFun_const Z (mem_univ (0:ℝ))) (hu j)
    · simpa only [zero_sub,Wire.read,Sum.elim_inl,Sum.elim_inr] using definable_binary_comp (f := (· - ·)) F.ops.sub
        (M.definableFun_const Z (mem_univ (0:ℝ))) (hz j)
  exact definable_binary_comp F.ops.add he (definable_binary_comp F.ops.add
    (definable_binary_comp F.ops.mul ht (M.definableFun_const _ (mem_univ _)))
    (definable_binary_comp F.ops.mul (definable_binary_comp F.ops.mul ht ht) (ha i)))

theorem tube_form (F : ExpField M) (T : Tensor I J L) (w : X → Wire (Triple I J L))
    (speed : Data X) (P : ArithmeticPath X) (hs : ∃ x, Safe P x) :
    Form M fun p : Data (TubeVars I J L X ⊕ L) =>
      tubeRel T w speed P (p ∘ Sum.inl) (p ∘ Sum.inr) := by
  let R := TubeVars I J L X ⊕ L
  let u (q : Data R) (i : I ⊕ J) := q (.inl (.inl i))
  have hu : DefinableMap M univ u := fun _ => DefinableFun.proj M
  have hQ : DefinableMap M univ (fun q => joinedValue T (u q)) := by
    intro k
    unfold joinedValue bilinearValue
    refine F.finsum _ (fun i => F.finsum _ (fun j => ?_))
    exact definable_binary_comp F.ops.mul (definable_binary_comp F.ops.mul
      (M.definableFun_const _ (mem_univ _)) (hu (.inl i))) (hu (.inr j))
  have hz : DefinableMap M univ (fun q : Data R => q ∘ Sum.inr) := fun _ => DefinableFun.proj M
  refine (close_form F hz hQ (definable_binary_comp F.ops.mul
      (M.definableFun_const _ (mem_univ 4)) (DefinableFun.proj M))).and ?_
  refine (safe_form F P hs (shifted_form F w speed hu (DefinableFun.proj M)
    (fun _ => DefinableFun.proj M) hz)).and ?_
  apply local_min_form F hz
  intro Z _ p z hp hz'
  exact definable_binary_comp (f := (· - ·)) F.ops.sub
    (barrier_form F P hs (shifted_form F w speed (fun _ => hp _) (hp _) (fun _ => hp _) hz'))
    (F.finsum _ fun j => definable_binary_comp F.ops.mul (hp _) (hz' j))

end MatrixComplexity.BatchedTop1
