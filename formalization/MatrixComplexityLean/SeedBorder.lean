import MatrixComplexityLean.TopBini

/-! # Pointwise tensor bounds over the real and complex fields -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

abbrev Tri (F A B C : Type) := A → B → C → F

section
variable [Field F]

/-- On finite coefficient grids this is ordinary tensor rank. Arbitrary
arguments are useful for pulling back a form before sampling a basis. -/
def Terms (T : Tri F A B C) (r : ℕ) :=
  ∃ (a : Fin r → A → F) (b : Fin r → B → F) (c : Fin r → C → F),
    ∀ i j k, T i j k = ∑ t, a t i * b t j * c t k

variable {T : Tri F A B C}

theorem Terms.pull (ht : Terms T r) (f : X → A) (g : Y → B) (h : Z → C) :
    Terms (fun x y z => T (f x) (g y) (h z)) r := by
  obtain ⟨a,b,c,hc⟩ := ht
  exact ⟨fun t => a t ∘ f,fun t => b t ∘ g,fun t => c t ∘ h,fun i j k => hc _ _ _⟩

theorem Terms.one (f : A → F) (g : B → F) (h : C → F) :
    Terms (fun x y z => f x * g y * h z) 1 :=
  ⟨fun _ => f,fun _ => g,fun _ => h,by simp⟩

theorem Terms.zero : Terms (0 : Tri F A B C) r :=
  ⟨0,0,0,by simp⟩

theorem Terms.add {U : Tri F A B C} (ht : Terms T r) (hu : Terms U s) :
    Terms (fun i j k => T i j k + U i j k) (r+s) := by
  obtain ⟨a,b,c,hc⟩ := ht
  obtain ⟨d,e,f,hf⟩ := hu
  refine ⟨Fin.append a d,Fin.append b e,Fin.append c f,fun i j k => ?_⟩
  simp [Fin.sum_univ_add,hc,hf]

theorem Terms.mono (ht : Terms T r) (hr : r ≤ s) : Terms T s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa using ht.add (Terms.zero (A:=A) (B:=B) (C:=C) (F:=F) (r:=l))

def box (T : Tri F A B C) (U : Tri F X Y Z) : Tri F (A×X) (B×Y) (C×Z) :=
  fun i j k => T i.1 j.1 k.1 * U i.2 j.2 k.2

theorem Terms.boxed {U : Tri F X Y Z} (ht : Terms T r) (hu : Terms U s) :
    Terms (box T U) (r*s) := by
  obtain ⟨a,b,c,hc⟩ := ht
  obtain ⟨d,e,f,hf⟩ := hu
  let φ := finProdFinEquiv (m:=r) (n:=s)
  refine ⟨fun t i => a (φ.symm t).1 i.1 * d (φ.symm t).2 i.2,
    fun t j => b (φ.symm t).1 j.1 * e (φ.symm t).2 j.2,
    fun t k => c (φ.symm t).1 k.1 * f (φ.symm t).2 k.2,fun i j k => ?_⟩
  rw [box,hc,hf,← Equiv.sum_comp φ,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

end

variable [RCLike F] {T : Tri F A B C}
def BR (T : Tri F A B C) (r : ℕ) := T ∈ closure {U | Terms U r}

theorem Terms.close (ht : Terms T r) : BR T r := subset_closure ht

theorem BR.stable {ι : Type} {l : Filter ι} [NeBot l] {U : ι → Tri F A B C}
    (h : ∀ᶠ i in l, BR (U i) r) (hlim : ∀ a b c, Tendsto (fun i => U i a b c) l (𝓝 (T a b c))) :
    BR T r :=
  isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
    tendsto_pi_nhds.mpr (hlim a b)) h

theorem mem_closure_of_continuous [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {X : Set A} {Y : Set B} {x : A}
    (hc : Continuous f) (hx : x ∈ closure X) (h : ∀ a ∈ X, f a ∈ Y) :
    f x ∈ closure Y := Set.MapsTo.closure (fun _ ha => h _ ha) hc hx

theorem BR.pull (ht : BR T r) (f : X → A) (g : Y → B) (h : Z → C) :
    BR (fun x y z => T (f x) (g y) (h z)) r := by
  let H : Tri F A B C → Tri F X Y Z := fun t x y z => t (f x) (g y) (h z)
  have hc : Continuous H := by unfold H; fun_prop
  exact mem_closure_of_continuous hc ht (fun u hu => Terms.pull hu f g h)

theorem BR.boxed {U : Tri F X Y Z} (ht : BR T r) (hu : BR U s) :
    BR (box T U) (r*s) := by
  let H : Tri F A B C × Tri F X Y Z → Tri F (A×X) (B×Y) (C×Z) :=
    fun t => box t.1 t.2
  have hc : Continuous H := by unfold H box; fun_prop
  have hx : (T,U) ∈ closure ({t | Terms t r} ×ˢ {u | Terms u s}) := by
    rw [closure_prod_eq]; exact ⟨ht,hu⟩
  exact mem_closure_of_continuous (f:=H) (x:=(T,U)) hc hx (fun t h => Terms.boxed h.1 h.2)

theorem BR.mono (ht : BR T r) (h : r ≤ s) : BR T s :=
  closure_mono (show {t : Tri F A B C | Terms t r} ⊆ {t | Terms t s} from
    fun _ hu => Terms.mono hu h) ht

theorem BR.mix [Fintype I] (ht : BR T r) (f : X → I → A) (u : X → I → F) :
    BR (fun x j k => ∑ i, u x i * T (f x i) j k) r := by
  let H : Tri F A B C → Tri F X B C := fun t x j k => ∑ i, u x i * t (f x i) j k
  apply mem_closure_of_continuous (f:=H) (by unfold H; fun_prop) ht
  rintro _ ⟨a,b,c,h⟩
  refine ⟨fun t x => ∑ i, u x i * a t (f x i),b,c,fun x j k => ?_⟩
  simp only [H,h,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem BR.cycle (ht : BR T r) : BR (fun j k i => T i j k) r := by
  let H : Tri F A B C → Tri F B C A := fun t j k i => t i j k
  apply mem_closure_of_continuous (f:=H) (by unfold H; fun_prop) ht
  rintro _ ⟨a,b,c,h⟩
  refine ⟨b,c,a,fun j k i => ?_⟩
  simp only [H,h]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem BR.flip (ht : BR T r) : BR (fun j i k => T i j k) r := by
  let H : Tri F A B C → Tri F B A C := fun t j i k => t i j k
  apply mem_closure_of_continuous (f:=H) (by unfold H; fun_prop) ht
  rintro _ ⟨a,b,c,h⟩
  refine ⟨b,a,c,fun j i k => ?_⟩
  simp only [H,h]
  exact Finset.sum_congr rfl fun _ _ => by ring

end MatrixComplexity.LimitedRandomness
