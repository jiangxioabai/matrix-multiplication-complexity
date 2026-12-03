import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite indexing of rank decompositions

A decomposition with at most `r` terms can be padded with zeros to give a
decomposition indexed by `Fin r`.
-/

namespace MatrixComplexity
namespace BilinearAlgorithms

theorem exists_fin_rank_terms_of_card_le {K : Type*} [CommSemiring K]
    {I J L ι : Type*} {r : ℕ} (terms : Finset ι) (hcard : terms.card ≤ r)
    (a : ι → I → K) (b : ι → J → K) (c : ι → L → K) :
    ∃ (A : Fin r → I → K) (B : Fin r → J → K) (C : Fin r → L → K),
      ∀ x y z, (∑ i ∈ terms, a i x * b i y * c i z) = ∑ i, A i x * B i y * C i z := by
  classical
  let e := (Finset.equivFin terms).symm
  let g := Fin.castLEEmb hcard
  let pad (i : Fin r) : (I → K) × ((J → K) × (L → K)) :=
    if hi : i.val < terms.card then
      let j := (e ⟨i.val, hi⟩).val
      (a j, b j, c j)
    else (0, 0, 0)
  have hpad (i : Fin terms.card) :
      pad (g i) = (a (e i).val, b (e i).val, c (e i).val) := by
    simp [pad, g, i.isLt]
  refine ⟨fun i => (pad i).1, fun i => (pad i).2.1, fun i => (pad i).2.2, fun x y z => ?_⟩
  calc
    (∑ i ∈ terms, a i x * b i y * c i z) =
        ∑ i : terms, a i.val x * b i.val y * c i.val z := by
      rw [← Finset.sum_attach, Finset.attach_eq_univ]
    _ = ∑ i : Fin terms.card, a (e i).val x * b (e i).val y * c (e i).val z :=
      (e.sum_comp _).symm
    _ = ∑ i : Fin terms.card, (pad (g i)).1 x * (pad (g i)).2.1 y *
        (pad (g i)).2.2 z := by simp only [hpad]
    _ = ∑ i ∈ Finset.univ.map g, (pad i).1 x * (pad i).2.1 y * (pad i).2.2 z := by
      rw [Finset.sum_map]
    _ = ∑ i, (pad i).1 x * (pad i).2.1 y * (pad i).2.2 z := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hnj : ¬j.val < terms.card := by
        intro hlt
        exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [pad, hnj]

end BilinearAlgorithms
end MatrixComplexity
