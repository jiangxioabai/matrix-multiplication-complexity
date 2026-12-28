import MatrixComplexityLean.TopEncoding

/-! # Reading a finite ternary alphabet by binary search and compression -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


def signWork (C m s : ℕ) :=
  bits m*(s+(m+fast C m)) + (s+scaleCost C m+fast C (2*m+2*m))

variable {rat : Bool} {D : Set (Data X)} {F : Data X → Data Y} {C t s a c : ℕ}

theorem read_signs (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    {u : Data X → Data I} (hu : DF u s) (S : Finset (I → Ordering))
    (hs : ∀ x ∈ D, sign ∘ u x ∈ S) (ht : S.card ^ 2 < 2^t)
    (done : ∀ U ⊆ D, Known U (fun x => sign ∘ u x) → Algorithm rat U F a c) :
    Algorithm rat D F (signWork C (Fintype.card I) s + a) (c+t+bits (Fintype.card I)) := by
  classical
  unfold signWork
  rw [add_assoc (bits _ * _)]
  apply binary_search (fun x => (support (u x)).card)
    (fun _ _ => Finset.card_le_univ _)
  · intro k _ hk
    exact ⟨_, hu.thenDo (coeff_cost h1 hk),fun _ _ => coeff_test _ _⟩
  intro U hU k hk he
  obtain ⟨g,hg,hg'⟩ := encode h1 hk
  have he' : 2 * Fintype.card I = signsSize I := by simp [signsSize]
  have ht' : (S.image pack).card ^ 2 < 2^t :=
    (Nat.pow_le_pow_left Finset.card_image_le _).trans_lt ht
  rw [he']
  apply compressed h2 (S.image pack) (hu.thenDo hg) (v := fun x => pack (sign ∘ u x))
    (fun x hx => hg' (u x) (he x hx)) (fun x hx => Finset.mem_image_of_mem _ (hs x (hU hx))) ht'
  intro V hV hv
  exact done V (hV.trans hU) fun x hx y hy => pack_injective (hv x hx y hy)

end MatrixComplexity.BatchedTop1
