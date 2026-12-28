import MatrixComplexityLean.CacheGenericPoint
import MatrixComplexityLean.CachePartials
import MatrixComplexityLean.CacheAlgebraicLifting

/-! # Differentiating polynomial identities at the generic point -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates.Tangent

open Tame Filter

variable {X Y : Type} {U : Ultrafilter X}

theorem algebraic_slope (D : Derivation ℤ (FieldAt U) (FieldAt U))
    (fixes : ∀ a, D (point U (fun _ => a)) = 0)
    (v w : X → Vec Y) (h : ∀ j, D (point U (fun x => v x j)) = point U (fun x => w x j))
    {f : Vec Y → ℝ} (hf : PolyExpr f) :
    ∃ r : X → ℝ, D (point U (fun x => f (v x))) = point U r ∧
      ∀ x, HasDerivAt (fun t : ℝ => f (v x + t • w x)) (r x) 0 := by
  induction hf with
  | const c => exact ⟨0,(fixes _).trans (map_zero _).symm,fun _ => hasDerivAt_const _ _⟩
  | coord j =>
    refine ⟨fun x => w x j,h j,fun x => ?_⟩
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (w x j)).const_add (v x j))
  | @add a b _ _ ha hb =>
    obtain ⟨ra,hea,hda⟩ := ha
    obtain ⟨rb,heb,hdb⟩ := hb
    refine ⟨ra + rb,?_,fun x => (hda x).add (hdb x)⟩
    change D (point U ((fun x => a (v x)) + (fun x => b (v x)))) = _
    rw [map_add,map_add,hea,heb,map_add]
  | @sub a b _ _ ha hb =>
    obtain ⟨ra,hea,hda⟩ := ha
    obtain ⟨rb,heb,hdb⟩ := hb
    refine ⟨ra - rb,?_,fun x => (hda x).sub (hdb x)⟩
    change D (point U ((fun x => a (v x)) - (fun x => b (v x)))) = _
    rw [map_sub,map_sub,hea,heb,map_sub]
  | @mul a b _ _ ha hb =>
    obtain ⟨ra,hea,hda⟩ := ha
    obtain ⟨rb,heb,hdb⟩ := hb
    let u := fun x => a (v x)
    let z := fun x => b (v x)
    refine ⟨ra * z + u * rb,?_,fun x => ?_⟩
    · change D (point U (u * z)) = _
      rw [map_mul,D.leibniz,hea,heb,map_add,map_mul,map_mul]
      simp only [smul_eq_mul,add_comm,mul_comm]
    · simpa only [zero_smul,add_zero,Pi.add_apply,Pi.mul_apply,u,z] using! (hda x).mul (hdb x)

theorem zero_slope (D : Derivation ℤ (FieldAt U) (FieldAt U))
    (fixes : ∀ a, D (point U (fun _ => a)) = 0)
    (v w : X → Vec Y) (h : ∀ j, D (point U (fun x => v x j)) = point U (fun x => w x j))
    {f : Vec Y → ℝ} (hf : PolyExpr f) (hz : ∀ x, f (v x) = 0) :
    ∀ᶠ x in U, HasDerivAt (fun t : ℝ => f (v x + t • w x)) 0 0 := by
  obtain ⟨r,he,hd⟩ := algebraic_slope D fixes v w h hf
  have hr : point U r = 0 := by
    rw [← he,show (fun x => f (v x)) = 0 from funext hz,map_zero,map_zero]
  filter_upwards [equal U r hr] with x hx
  exact hx ▸ hd x

end MatrixComplexity.TransformerCacheUpdates.Tangent
