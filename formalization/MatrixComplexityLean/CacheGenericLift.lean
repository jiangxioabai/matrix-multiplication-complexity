import MatrixComplexityLean.CachePartials
import MatrixComplexityLean.CachePolynomialTangent

/-! # Simultaneous real tangent witnesses for a dense polynomial projection -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates.Tangent

open Tame Filter

variable {X Y Z E : Type} [Fintype Y] [Fintype E] [DecidableEq Y]

/-- A Zariski dense input family lifts into the common zero set. At one real
witness above the family each coordinate tangent direction lifts as well.
This statement concerns the linearized equations only. -/
theorem real_tangent {A : X → Vec Y} (hd : NoPolynomialRelation A)
    (f : E → Vec (Y ⊕ Z) → ℝ) (hf : ∀ e, PolyExpr (f e))
    (hr : ∀ x, ∃ z, ∀ e, f e (Sum.elim (A x) z) = 0) :
    ∃ (x : X) (z : Vec Z) (dz : Y → Vec Z), (∀ e, f e (Sum.elim (A x) z) = 0) ∧
      ∀ i e, HasDerivAt (fun t : ℝ => f e (Sum.elim (A x) z +
        t • Sum.elim (fun j => if i = j then (1:ℝ) else 0) (dz i))) 0 0 := by
  classical
  choose z hz using hr
  obtain ⟨U,hU⟩ := generic_filter hd
  letI := constants U
  haveI : CharZero (FieldAt U) := charZero_of_injective_algebraMap
    (algebraMap ℝ (FieldAt U)).injective
  have ha : AlgebraicIndependent ℝ (fun j => point U (fun x => A x j)) :=
    generic_coordinates U hU
  choose D hD hA using partials ha
  choose dz hdz using fun i j => represent U (D i (point U (fun x => z x j)))
  let v := fun x => Sum.elim (A x) (z x)
  let w := fun i x => Sum.elim (fun j => if i = j then (1:ℝ) else 0) (fun j => dz i j x)
  have h (i) (j : Y ⊕ Z) :
      D i (point U (fun x => v x j)) = point U (fun x => w i x j) := by
    rcases j with j|j
    · change D i (point U (fun x => A x j)) =
        point U (fun _ => if i = j then (1:ℝ) else 0)
      rw [hA]
      by_cases he : i = j
      · simp only [he, if_true]; exact (map_one (point U)).symm
      · simp only [if_neg he]; exact (map_zero (point U)).symm
    · exact (hdz i j).symm
  have ht : ∀ᶠ x in U, ∀ i e, HasDerivAt (fun t : ℝ => f e (v x + t • w i x)) 0 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun e =>
      zero_slope (D i) (hD i) v (w i) (h i) (hf e) (fun x => hz x e)
  obtain ⟨x,hx⟩ := ht.exists
  exact ⟨x,z x,fun i j => dz i j x,hz x,hx⟩

end MatrixComplexity.TransformerCacheUpdates.Tangent
