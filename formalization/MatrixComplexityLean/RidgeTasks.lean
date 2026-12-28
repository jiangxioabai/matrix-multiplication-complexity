import MatrixComplexityLean.RidgeInvert

/-! # One arithmetic, or extended arithmetic, cost measure for all six problems -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable {n d s t : ℕ} {ext : Bool} {U : Set (Data X)} {V : Set (Data I)}
  {f : Data X → Data I} {g : Data I → Data J}

/-- In the ordinary arithmetic model the same program is required to use
zero transcendental instructions. Both versions charge divisions. -/
def Gates (ext : Bool) (U : Set (Data X)) (f : Data X → Data I) (s : ℕ) : Prop :=
  Budget U f s (if ext then s else 0)

def minimum (ext : Bool) (U : Set (Data X)) (f : Data X → Data I) : ℕ :=
  sInf {s | Gates ext U f s}

theorem Gates.le (h : Gates ext U f s) : minimum ext U f ≤ s :=
  csInf_le (s:={s | Gates ext U f s}) (OrderBot.bddBelow _) h

theorem Gates.extended (h : Gates ext U f s) : EAC U f s := Budget.eac h

theorem Gates.ordinary (ext : Bool) (h : AC U f s) : Gates ext U f s :=
  h.mono le_rfl (Nat.zero_le _)

theorem Gates.optimal (ext : Bool) (h : AC U f s) : Gates ext U f (minimum ext U f) :=
  csInf_mem (s:={s | Gates ext U f s}) ⟨s,ordinary ext h⟩

theorem Gates.mono (h : Gates ext U f s) (hst : s ≤ t) : Gates ext U f t :=
  Budget.mono h hst (by cases ext <;> simp [hst])

theorem Gates.view (h : Gates ext U f s) (ρ : J → I) :
    Gates ext U (fun x i => f x (ρ i)) s := Budget.view h ρ

theorem Gates.congrOn {f' : Data X → Data I} (h : Gates ext U f s)
    (he : ∀ x ∈ U, ∀ i, f x i = f' x i) : Gates ext U f' s := Budget.congrOn h he

theorem Gates.congr {f' : Data X → Data I} (h : Gates ext U f s)
    (he : ∀ x i, f x i = f' x i) : Gates ext U f' s := Budget.congr h he

theorem Gates.keep [Fintype X] (h : Gates ext U f s) :
    Gates ext U (fun x => Sum.elim x (f x)) s := Budget.keepInputs h

theorem Gates.after (h : Gates ext V g s) (hf : DF f 0) (hm : MapsTo f U V) :
    Gates ext U (fun x => g (f x)) s := by
  have ht := (Budget.of_df hf U).compOn h hm
  rw [zero_add,zero_add] at ht
  exact ht

theorem Gates.thenDF (h : Gates ext U f s) (hg : DF g t) :
    Gates ext U (fun x => g (f x)) (s+t) :=
  (Budget.thenDF h hg).mono le_rfl (by cases ext <;> simp)

abbrev ResponseIn (n d : ℕ) := IJ n d ⊕ Fin n
abbrev PredictionIn (n d : ℕ) := ResponseIn n d ⊕ Fin d

def left (x : Data (ResponseIn n d)) : Design n d ℝ := of fun i j => x (.inl (i,j))
def rhs (x : Data (ResponseIn n d)) : Data (Fin n) := fun i => x (.inr i)
def train (x : Data (PredictionIn n d)) : Data (ResponseIn n d) := fun i => x (.inl i)
def ask (x : Data (PredictionIn n d)) : Data (Fin d) := fun i => x (.inr i)

def weights (x : Data (ResponseIn n d)) : Data (Fin d) :=
  (gram (left x))⁻¹ *ᵥ ((left x)ᵀ *ᵥ rhs x)

def prediction (x : Data (PredictionIn n d)) (_ : Unit) := ask x ⬝ᵥ weights (train x)

def fixed (i : Fin n) (j : Fin d) (x : Data (IJ n d)) (_ : Unit) := entry i j x
def firstSolve (i : Fin n) (x : Data (IJ n n)) (_ : Unit) := invEntry i x

def inversion (x : Data (IJ n n)) := pack (matrixOf x)⁻¹
def solve (x : Data (ResponseIn n n)) := (left x)⁻¹ *ᵥ rhs x
def solveDomain (n : ℕ) : Set (Data (ResponseIn n n)) := {x | IsUnit (left x).det}

def predictionCost (ext : Bool) (n d : ℕ) := minimum ext univ (prediction (n:=n) (d:=d))
def weightCost (ext : Bool) (n d : ℕ) := minimum ext univ (weights (n:=n) (d:=d))
def fixedCost (ext : Bool) (i : Fin n) (j : Fin d) := minimum ext univ (fixed i j)
def solveCost (ext : Bool) (n : ℕ) := minimum ext (solveDomain n) solve
def firstCost (ext : Bool) (i : Fin n) := minimum ext (fullRank n) (firstSolve i)
def inverseCost (ext : Bool) (n : ℕ) := minimum ext (fullRank n) inversion
def multiplyCost (ext : Bool) (n : ℕ) := minimum ext univ (matrixMap (Fin n) (Fin n) (Fin n))

theorem fixed_of_prediction (i : Fin n) (j : Fin d)
    (h : Gates ext univ (prediction (n:=n) (d:=d)) s) : Gates ext univ (fixed i j) s := by
  let a := fun x : Data (IJ n d) => Sum.elim (Sum.elim x (Pi.single i (1:ℝ) : Fin n → ℝ)) (Pi.single j (1:ℝ) : Fin d → ℝ)
  have ha : DF a 0 := hardwire _ (by
    rintro ((u|u)|u)
    · exact Or.inr ⟨u,fun _ => rfl⟩
    · exact Or.inl ⟨_,fun _ => rfl⟩
    · exact Or.inl ⟨_,fun _ => rfl⟩)
  apply (h.after ha (U:=univ) (fun _ _ => trivial)).congr
  intro x _
  change Pi.single j 1 ⬝ᵥ ((gram (matrixOf x))⁻¹ *ᵥ ((matrixOf x)ᵀ *ᵥ Pi.single i 1)) = _
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem first_of_solve (i : Fin n) (h : Gates ext (solveDomain n) solve s) :
    Gates ext (fullRank n) (firstSolve i) s := by
  let a := fun x : Data (IJ n n) => Sum.elim x (Pi.single i (1:ℝ) : Fin n → ℝ)
  have ha : DF a 0 := hardwire _ (by
    rintro (u|u)
    · exact Or.inr ⟨u,fun _ => rfl⟩
    · exact Or.inl ⟨_,fun _ => rfl⟩)
  apply ((h.after ha (U:=fullRank n) (fun _ hx => hx)).view (fun _ : Unit => i)).congr
  intro x _
  change ((matrixOf x)⁻¹ *ᵥ Pi.single i 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

end MatrixComplexity.RidgePrediction
