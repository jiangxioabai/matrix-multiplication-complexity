import MatrixComplexityLean.RidgeDetection

/-! # Finite reductions for a single fixed response and query -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {n d m k s : ℕ}

def offset (r a m : ℕ) (h : a + m ≤ r) : Fin m ↪ Fin r where
  toFun i := ⟨a+i.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; simp at h; omega

theorem square_reduction (series : IteratedPuiseux)
    (o : Fin n) (f : Scalar (IJ n n)) {U : Set (Data (IJ n n))}
    (ho : IsOpen U) (hu : IsPreconnected U) (hne : U.Nonempty)
    (hf : f = entry o o ∨ f = invEntry o ∧ U ⊆ fullRank n)
    (hc : EAC U (fun x (_ : Unit) => f x) s) :
    Border (target (n/3) (n/3)) (12*s) := by
  let u := offset n 0 (n/3) (by omega)
  let w := offset n (n/3) (n/3) (by omega)
  let v := offset n (2*(n/3)) (n/3) (by omega)
  have huw (i j) : u i < w j := by change 0+i.val < n/3+j.val; omega
  have hwv (i j) : w i < v j := by change n/3+i.val < 2*(n/3)+j.val; omega
  exact circuit_obstruction series ho hu hne (square_detects huw hwv o hne f hf) hc

theorem square_prediction (series : IteratedPuiseux) (o : Fin n)
    (hc : EAC univ (fun x (_ : Unit) => entry o o x) s) :
    Border (target (n/3) (n/3)) (12*s) :=
  square_reduction series o _ isOpen_univ isPreconnected_univ univ_nonempty (.inl rfl) hc

theorem square_inverse (series : IteratedPuiseux) (o : Fin n)
    (hc : EAC (fullRank n) (fun x (_ : Unit) => invEntry o x) s) :
    Border (target (n/3) (n/3)) (12*s) := by
  obtain ⟨U,ho,hu,hne,hsub⟩ := interior_fullRank n
  exact square_reduction series o _ ho hu hne (.inr ⟨rfl,hsub⟩) (hc.restrict hsub)

def fixedRow (hnd : d ≤ n) (hd : 16 ≤ d) : Fin n :=
  response (rectangularRidgeDesign_capacity hnd).1 ⟨0,by omega⟩

def fixedCol (hnd : d ≤ n) (hd : 16 ≤ d) : Fin d :=
  query (rectangularRidgeDesign_capacity hnd).2 ⟨0,by omega⟩

theorem fixed_indices (hnd : d ≤ n) (hd : 16 ≤ d) :
    (fixedRow hnd hd).val = 2*(n/4 + 2*(d/16)) ∧ (fixedCol hnd hd).val = 2*(d/16) :=
  ⟨ridgeRowIndex_response _ _,ridgeColumnIndex_query _ _⟩

theorem rectangular_reduction (series : IteratedPuiseux)
    (hnd : d ≤ n) (hd : 16 ≤ d)
    (hc : EAC univ (fun x (_ : Unit) => entry (fixedRow hnd hd) (fixedCol hnd hd) x) s) :
    Border (target (d/16) (n/4)) (12*s) := by
  let u := offset (2*(d/16)) 0 (d/16) (by omega)
  let v := offset (2*(d/16)) (d/16) (d/16) (by omega)
  have huv (i j) : u i < v j := by change 0+i.val < d/16+j.val; omega
  obtain ⟨hn,he⟩ := rectangularRidgeDesign_capacity hnd
  exact circuit_obstruction series isOpen_univ isPreconnected_univ univ_nonempty
    (rect_detects hn he huv ⟨0,by omega⟩) hc

end MatrixComplexity.RidgePrediction
