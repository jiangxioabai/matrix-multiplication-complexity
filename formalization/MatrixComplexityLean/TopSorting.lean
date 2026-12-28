import MatrixComplexityLean.TopPatterns

/-! # Parallel comparisons followed by nonuniform finite control -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


/-- A round probes at most n pairs of a hidden permutation. Repeated
or unused probes can be padded by self-comparisons. -/
def Sorts (n : ℕ) : ℕ → Set (Equiv.Perm (Fin n)) → Prop
  | 0, S => S.Subsingleton
  | k+1, S => ∃ u v : Fin n → Fin n, ∀ U ⊆ S,
      (∀ a ∈ U, ∀ b ∈ U, ∀ j, a (u j) ≤ a (v j) ↔ b (u j) ≤ b (v j)) → Sorts n k U

/-- The logarithmic depth sorting network theorem in a parallel query formulation. -/
def AKS (R : ℕ) := ∀ n, Sorts n (R*bits n) univ

variable {C R k n d : ℕ} {rat : Bool}

def roundWork (C n d : ℕ) := signWork C (n*n) (rectWork n d n+n*n)
def roundTests (n d : ℕ) := infoBits n d + bits (n*n)

def orderData (x : Data (Batch n n d)) := fun i => place (similarity x i)

theorem compare_rounds (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) {F : Data (Batch n n d) → Data Y}
    (out : ∀ x y, orderData x = orderData y → F x = F y)
    (k : ℕ) (D : Set (Data (Batch n n d))) (hk : ∀ i,
      Sorts n k ((fun x => orderData x i) '' D)) :
    Algorithm rat D F (k*roundWork C n d) (k*roundTests n d) := by
  classical
  induction k generalizing D with
  | zero =>
    intro m P ts
    apply Leaves.of_known
    intro x hx y hy
    exact out _ _ (funext fun i => (show ((fun x => orderData x i) '' D).Subsingleton from hk i)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  | succ k ih =>
    simp only [Sorts] at hk
    choose u v hv using hk
    obtain ⟨S,hs,he⟩ := patterns alon u v d
    have run := read_signs (D := D) (rat := rat) (F := F) (a := k*roundWork C n d)
      (c := k*roundTests n d) h1 h2 (diff_cost u v d) S (fun x _ => he x) hs
    simp only [Fintype.card_prod,Fintype.card_fin] at run
    rw [Nat.succ_mul,Nat.succ_mul,add_comm (k*roundWork ..),roundTests,
      ← add_assoc (k*_)]
    apply run
    intro U hU hu
    apply ih
    intro i
    apply hv i _ (image_mono hU)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ j
    simp only [orderData,place_le,sign_leads]
    have hj := congrFun (hu x hx y hy) (i,j)
    simp only [Function.comp_apply,scoreDifference] at hj
    rw [hj]

def sortingWork (C R n d : ℕ) := R*bits n*roundWork C n d
def sortingTests (R n d : ℕ) := R*bits n*roundTests n d

theorem sorting_upper (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R)
    (F : Data (Batch n n d) → Data Y)
    (out : ∀ x y, orderData x = orderData y → F x = F y) :
    Algorithm rat univ F (sortingWork C R n d) (sortingTests R n d) := by
  have mono (k : ℕ) (S U : Set (Equiv.Perm (Fin n))) (h : Sorts n k S) (hu : U ⊆ S) :
      Sorts n k U := by
    cases k with
    | zero => exact fun _ ha _ hb => h (hu ha) (hu hb)
    | succ k =>
      obtain ⟨u,v,hv⟩ := h
      exact ⟨u,v,fun W hw => hv W (hw.trans hu)⟩
  exact compare_rounds h1 h2 alon out _ univ fun i =>
    mono _ _ _ (aks n) (subset_univ _)

theorem ordered_upper (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R) (hk : k ≤ n) (d : ℕ) :
    Algorithm rat univ (ordering (r := n) (d := d) hk)
      (sortingWork C R n d) (sortingTests R n d) := by
  apply sorting_upper h1 h2 alon aks
  intro x y he
  funext p
  unfold ordering
  rw [show place (similarity x p.1) = _ from congrFun he p.1]
  rfl

theorem rational_upper (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R) (n d : ℕ) [NeZero n] :
    Algorithm true univ (predict (r := n) (c := n) (d := d))
      (sortingWork C R n d) (sortingTests R n d) := by
  apply sorting_upper h1 h2 alon aks
  intro x y he
  funext i
  unfold predict
  suffices best (similarity x i) = best (similarity y i) by rw [this]
  apply (best_iff ..).mpr
  intro j
  change leads _ _ _
  rw [← place_le,show place (similarity x i) = place (similarity y i) from congrFun he i,
    place_le]
  exact best_spec _ _

end MatrixComplexity.BatchedTop1
