import MatrixComplexityLean.RidgeEvaluation

/-! # The square and rectangular specializations satisfy the obstruction -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {r k m n d : ℕ}

def liftedSquare [Algebra ℝ K] [Algebra ℂ K] (s : Env r k (IJ r r) K) (o : Fin r) :
    Sq r K := Matrix.of fun a b => s.η⁻¹ * W s o a b + 1 * noise s (a,b)

theorem square_access [Algebra ℝ K] [Algebra ℂ K] (s : Env r k (IJ r r) K) (o : Fin r) :
    s.N.bridge.Mat (fun _ => s.η • liftedSquare s o) (W s o) := by
  intro i j
  have hg : s.N.At (W s o i j) (W s o i j) := W_at s o i j
  have hh : s.N.At (noise s (i,j)) (noise s (i,j)) := s.nc _ (s.cz _)
  change s.N.At (s.η*(s.η⁻¹ * W s o i j + 1 * noise s (i,j))) (W s o i j)
  simpa [mul_add,← mul_assoc,s.en] using hg.add (s.nη.mul hh)

attribute [-instance] Module.complexToReal in
theorem square_detects {u v w : Fin k ↪ Fin r} (uw : ∀ i j, u i < w j)
    (wv : ∀ i j, w i < v j) (o : Fin r) {U : Set (Data (IJ r r))} (hu : U.Nonempty)
    (f : Scalar (IJ r r)) (hf : f = entry o o ∨ f = invEntry o ∧ U ⊆ fullRank r) :
    Detects (Params r k (IJ r r)) (fun l => v l.2) (target k k) U f := by
  intro K _ _ _ _ s
  let M := liftedSquare s o
  let y := fun i : IJ r r => M i.1 i.2
  refine ⟨y,square s o u v w,?_,square_leading s o uw wv,?_,?_,?_⟩
  · apply dual_add s (fun i => s.η⁻¹ * W s o i.1 i.2) 1 one_ne_zero
    · intro g i
      rw [(perturb s g).leibniz,perturb_W,(perturb s g).leibniz_inv]
      have h : perturb s g s.η = 0 := s.dη _
      simp [h]
    · simp
  · intro x hx
    exact Stillsq s o u v w (still_flat _ _ hx) (fun i => s.good i hx.1)
  · intro i
    have hη := Stillsq s o u v w (still_eta s o) s.ηreg
    have hG := Stillsq s o u v w (still_noise s o i) (fun j => s.good j (s.cz _))
    change s.V.Plain _ (s.η⁻¹ * W s o i.1 i.2 + 1 * noise s i)
    rw [one_mul]
    exact ((hη.inv s.ηinv).mul (square_W s o uw wv _ _)).add hG.plain
  · intro A ha _ i hi
    have ht : s.N.At (s.η⁻¹ * A.val f) ((W s o)⁻¹ o o) := by
      rcases hf with rfl|⟨rfl,hs⟩
      · rw [eval_entry A (M:=M) ha hu]
        exact scaled_predictor s.en s.nη (square_access s o) (W_unit s o) o o
      · rw [eval_inverse A (M:=M) ha hu hs]
        have hv := (square_access s o).inv (W_unit s o)
        simp only [scalar_inv _ s.en] at hv
        exact hv o o
    exact W_poles s o i (s.restrict i ht ((s.V.reg i).mul_mem (s.ηinv i) hi))

variable (hn : 2*k + 4*r ≤ n) (hd : 2*r ≤ d)

def liftedRect [Algebra ℝ K] [Algebra ℂ K] (s : Env r k (IJ n d) K) (o : Fin r) :
    Design n d K := Matrix.of fun a b => recX s o hn hd a b + s.η * noise s (a,b)

theorem rect_access [Algebra ℝ K] [Algebra ℂ K] (s : Env r k (IJ n d) K) (o : Fin r) :
    s.N.bridge.Mat (fun _ => liftedRect hn hd s o) (recX s o hn hd) := by
  intro i j
  have hg : s.N.At (recX s o hn hd i j) (recX s o hn hd i j) := recX_at s o hn hd i j
  have hh : s.N.At (noise s (i,j)) (noise s (i,j)) := s.nc _ (s.cz _)
  change s.N.At (recX s o hn hd i j + s.η * noise s (i,j)) _
  simpa using hg.add (s.nη.mul hh)

theorem rect_detects {u v : Fin m ↪ Fin r} (uv : ∀ i j, u i < v j) (o : Fin r) :
    Detects (Params r k (IJ n d)) (fun l => v l.2) (target m k) univ
      (entry (response hn o) (query hd o)) := by
  intro K _ _ _ _ s
  let M := liftedRect hn hd s o
  let y := fun i : IJ n d => M i.1 i.2
  refine ⟨y,rect s o u v,?_,rect_leading s o uv,?_,?_,?_⟩
  · exact dual_add s (fun i => recX s o hn hd i.1 i.2) s.η s.en
      (fun f i => perturb_recX s o hn hd _ _ _) (fun _ => s.dη _)
  · intro x hx
    exact Stillrect s o u v (still_flat _ _ hx) (fun i => s.good i hx.1)
  · intro i
    have hη := Stillrect s o u v (still_eta s o) s.ηreg
    have hG := Stillrect s o u v (still_noise s o i) (fun j => s.good j (s.cz _))
    exact (recX_plain s o hn hd u v _ _).add (hη.mul hG.plain)
  · intro A ha _ i hi
    obtain ⟨hunit,hpole⟩ := design_pole hn hd (block s false) (block s true)ᵀ _ (W_unit s o) o
    have ht : s.N.At (A.val (entry (response hn o) (query hd o)))
        (algebraMap ℂ K Complex.I * (W s o)⁻¹ o o) := by
      rw [eval_entry A (M:=M) ha univ_nonempty,← hpole]
      exact predictor_at (rect_access hn hd s o) hunit _ _
    have he := s.restrict i ht hi
    have hne : algebraMap ℂ K Complex.I ≠ 0 := (map_ne_zero _).mpr Complex.I_ne_zero
    apply W_poles s o i
    simpa [← mul_assoc,hne] using (s.V.reg i).mul_mem (s.good i (s.core.inv_mem (s.ct Complex.I))) he

end MatrixComplexity.RidgePrediction
