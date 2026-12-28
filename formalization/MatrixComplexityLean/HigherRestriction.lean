import MatrixComplexityLean.HigherWeightedCycle
import MatrixComplexityLean.HigherTriangles

/-! # Substituting the induced diagonal at no arithmetic cost -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open Function

abbrev PVars (n d : ℕ) := Tables n d ⊕ Triple n

def scalar (x : Data (PVars n d)) :=
  ∑ t : Triple n, cp (fun i => x (.inl i)) t * x (.inr t)

namespace Triangles

variable (F : Triangles m d)

def ip : Fin d ↪ Pair m := ⟨fun l => (F.i l,F.p l),by
  intro a b h
  exact (F.exactness a b b (congrArg Prod.snd h) rfl (congrArg Prod.fst h.symm)).1⟩

def pr : Fin d ↪ Pair m := ⟨fun l => (F.p l,F.r l),by
  intro a b h
  exact (F.exactness a b a (congrArg Prod.fst h) (congrArg Prod.snd h.symm) rfl).1⟩

def ir : Fin d ↪ Pair m := ⟨fun l => (F.i l,F.r l),by
  intro a b h
  exact (F.exactness a a b rfl (congrArg Prod.snd h) (congrArg Prod.fst h.symm)).2⟩

def wire (x : Data (PVars n d)) : Data (CycleVars n m)
  | .inl (i,s,p) => relabel F.ip (fun l => .inl (.inl (s,l))) x (i,p)
  | .inr (.inl (j,p,r)) => relabel F.pr (fun l => .inl (.inr (.inl (j,l)))) x (p,r)
  | .inr (.inr (.inl (i,r,t))) => relabel F.ir (fun l => .inl (.inr (.inr (t,l)))) x (i,r)
  | .inr (.inr (.inr (j,t,s))) => x (.inr (s,j,t))

theorem free (n : ℕ) : DF (F.wire (n:=n)) 0 := by
  apply alias_work
  rintro (⟨i,s,p⟩|⟨j,p,r⟩|⟨i,r,t⟩|⟨j,t,s⟩)
  · exact relabel_alias (X:=PVars n d) F.ip (fun l => .inl (.inl (s,l))) (i,p)
  · exact relabel_alias (X:=PVars n d) F.pr (fun l => .inl (.inr (.inl (j,l)))) (p,r)
  · exact relabel_alias (X:=PVars n d) F.ir (fun l => .inl (.inr (.inr (t,l)))) (i,r)
  · exact Or.inr ⟨.inr (s,j,t),fun _ => rfl⟩

def paths (t : Triple n × Fin d) : Walk n m :=
  ((F.i t.2,t.1.2.1),(t.1.1,F.r t.2),(t.1.2.2,F.p t.2))

theorem paths_inj : Injective (F.paths (n:=n)) := by
  rintro ⟨⟨s,j,t⟩,l⟩ ⟨⟨s',j',t'⟩,l'⟩ h
  simp only [paths,Prod.mk.injEq] at h
  have he : l = l' := F.ip.injective (Prod.ext h.1.1 h.2.2.2)
  simp [he,h.1.2,h.2.1.1,h.2.2.1]

theorem restrict (x : Data (PVars n d)) :
    scalar x = weightedCycle (F.wire x) := by
  unfold scalar cp weightedCycle
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_of_injective F.paths F.paths_inj
  · rintro ⟨⟨i,j⟩,⟨s,r⟩,⟨t,p⟩⟩ h
    by_cases ha : (i,p) ∈ Set.range F.ip
    · by_cases hb : (p,r) ∈ Set.range F.pr
      · by_cases hc : (i,r) ∈ Set.range F.ir
        · obtain ⟨a,ha⟩ := ha
          obtain ⟨b,hb⟩ := hb
          obtain ⟨c,hc⟩ := hc
          have h₁ : F.p a = p := congrArg Prod.snd ha
          have h₂ : F.r b = r := congrArg Prod.snd hb
          have h₃ : F.i a = i := congrArg Prod.fst ha
          obtain ⟨rfl,rfl⟩ := F.exactness a b c
            (h₁.trans (congrArg Prod.fst hb.symm)) (h₂.trans (congrArg Prod.snd hc.symm))
            ((congrArg Prod.fst hc).trans h₃.symm)
          exact (h ⟨((s,j,t),a),by simp [paths,h₁,h₂,h₃]⟩).elim
        · simp [monomial,wire,relabel_miss _ _ _ _ hc]
      · simp [monomial,wire,relabel_miss _ _ _ _ hb]
    · simp [monomial,wire,relabel_miss _ _ _ _ ha]
  · rintro ⟨⟨s,j,t⟩,l⟩
    have h₁ : (F.i l,F.p l) = F.ip l := rfl
    have h₂ : (F.p l,F.r l) = F.pr l := rfl
    have h₃ : (F.i l,F.r l) = F.ir l := rfl
    simp only [paths,monomial,wire,h₁,h₂,h₃,relabel_at,mul_assoc]

end Triangles

theorem scalar_work {j b l : ℕ} (S : Crossing m j l) (hn : n ≤ j*b) (F : Triangles m d) :
    DF (fun (x : Data (PVars n d)) (_ : Unit) => scalar x)
      (crossWork n m j b l) := by
  have h := (F.free n).thenDo (weighted_work S hn)
  rw [zero_add] at h
  exact h.congr fun x _ => (F.restrict x).symm

end MatrixComplexity.TensorAttention
