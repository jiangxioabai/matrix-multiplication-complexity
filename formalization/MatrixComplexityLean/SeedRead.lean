import MatrixComplexityLean.SeedTransport

/-! # Definability and evaluation of analytic paths at germ arguments -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {L : Lens F K} {o : Alphabet F}
    {T : Type} [Fintype T] (S : Straight F I T m)


theorem Expr.sim (o : Alphabet F) :
    Simulation (RingHom.id F) o o (fun f : Sample F J → F => fun _ => Expr o f) :=
  ⟨Expr.const,fun e d => e.add d,fun e d => e.mul d,fun e => e.neg,fun e => e.inv,
    fun e => e.exp,fun e => e.log⟩

theorem ExprVec.res {x : Sample F J → I → F} (h : ExprVec o x) :
    ExprVec o fun y => S.res (RingHom.id F) o (x y) :=
  fun i => (Expr.sim o).res S (x:=x) (k:=0) h i

theorem ExprVec.force {x : Sample F J → I → F} (h : ExprVec o x) :
    ExprVec o fun y => S.force (RingHom.id F) o (x y) :=
  fun i => (Expr.sim o).force S (x:=x) (k:=0) h i

namespace Extension
variable (E : Extension o L)

theorem sim : Simulation L.lift o E.ops
    (fun f x => ∀ᶠ t in puncture, L.read t x = f t) where
  const := L.const
  add := by
    intro a b u v ha hb
    filter_upwards [ha,hb,L.add u v] with t h h' he using by rw [he,h,h']
  mul := by
    intro a b u v ha hb
    filter_upwards [ha,hb,L.mul u v] with t h h' he using by rw [he,h,h']
  neg := by
    intro a u ha
    filter_upwards [ha,L.neg u] with t h he using by rw [he,h]
  inv := by
    intro a u ha
    filter_upwards [ha,L.inv u] with t h he using by rw [he,h]
  exp := by
    intro a u ha
    filter_upwards [ha,E.exp u] with t h he using by rw [he,h]
  log := by
    intro a u ha
    filter_upwards [ha,E.log u] with t h he using by rw [he,h]

theorem res (x : I → K) : ∀ᶠ t in puncture,
    down L t (S.res L.lift E.ops x) = S.res (RingHom.id F) o (down L t x) :=
  (eventually_all.mpr fun i => E.sim.res S (x:=fun t => down L t x) (k:=x)
    (fun _ => Eventually.of_forall fun _ => rfl) i).mono fun _ h => funext h

theorem force (x : I → K) : ∀ᶠ t in puncture,
    down L t (S.force L.lift E.ops x) = S.force (RingHom.id F) o (down L t x) :=
  (eventually_all.mpr fun i => E.sim.force S (x:=fun t => down L t x) (k:=x)
    (fun _ => Eventually.of_forall fun _ => rfl) i).mono fun _ h => funext h

theorem valid_gate {a b : K} {g : Op}
    (h : ∀ᶠ t in puncture, g.valid o (L.read t a) (L.read t b)) :
    g.valid E.ops a b := by
  cases g
  · trivial
  · exact read_nonzero h
  · rw [Op.valid,E.unary]; exact h.exists.choose_spec
  · rw [Op.valid,E.unary]
    refine ⟨h.exists.choose_spec.1,(E.pos _).mpr (h.mono fun _ he => he.2.1),?_,
      read_nonzero (h.mono fun _ he => he.2.2.2)⟩
    apply L.same
    filter_upwards [h,E.exp (E.ops.logarithm a),E.log a] with t ht he hu
    rw [he,hu]
    exact ht.2.2.1

theorem valid {x : I → K}
    (h : ∀ᶠ t in puncture, S.valid (RingHom.id F) o (down L t x)) :
    S.valid L.lift E.ops x := by
  have hu := E.sim.run S (x:=fun t => down L t x) (k:=x)
    (fun _ => Eventually.of_forall fun _ => rfl)
  intro i
  apply E.valid_gate
  filter_upwards [h,E.sim.app (S.gate i).left (fun j _ => hu j),
    E.sim.app (S.gate i).right (fun j _ => hu j)] with t ht he hf
  rw [he,hf]
  exact ht i

end Extension

end MatrixComplexity.LimitedRandomness
