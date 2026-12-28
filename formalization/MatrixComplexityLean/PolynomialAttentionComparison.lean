import MatrixComplexityLean.PolynomialAttentionLocalRecovery

/-! # Exact comparison of local, global and division-free sizes -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork ArithmeticFormula Set Filter JetCircuit
open MatrixProductVerification.ReverseCompiler
open scoped Topology

variable {N d r s : ℕ}

/-- The scalar complexity of a globally regular program and its
division-free counterpart. The existence proofs accompany each use. -/
def minimumDF {I J : Type*} (f : Data I → Data J) : ℕ := sInf {s | DF f s}
def minimumEAC {I J : Type*} (f : Data I → Data J) : ℕ := sInf {s | EAC univ f s}

theorem minimumDF_le {I J : Type*} {f : Data I → Data J} (h : DF f s) : minimumDF f ≤ s :=
  csInf_le (OrderBot.bddBelow _) h

theorem minimumEAC_le {I J : Type*} {f : Data I → Data J} (h : EAC univ f s) : minimumEAC f ≤ s :=
  csInf_le (OrderBot.bddBelow _) h

theorem numerator_of_scores (r : ℕ)
    (h : DF (fun (z : Data (Inputs N d)) (p : Fin N × Fin N) => score z p.1 p.2) s) :
    DF (numerator N d r) (s+(N*N)*taylorCost r + N*(N*2)) := by
  have ht := (h.thenDo (df_taylor _ r)).keepInputs
  have hu := ht.thenDo (df_dot (fun (i j : Fin N) => Sum.inr (i,j)) (fun _ j => Sum.inl (vPort j)))
  simpa only [Fintype.card_prod, Fintype.card_fin] using! hu

theorem df_numerator (N d r : ℕ) :
    DF (numerator N d r) (N*N*(d*2)+(N*N)*taylorCost r+N*(N*2)) := by
  apply numerator_of_scores
  simpa only [Fintype.card_prod, Fintype.card_fin] using! df_dot
    (fun (p : Fin N × Fin N) (k : Fin d) => qPort p.1 k) (fun p k => kPort p.2 k)

def B (N d r : ℕ) := minimumDF (numerator N d r)
def C (N d r : ℕ) := minimumEAC (attention N d r)

theorem B_attained (N d r : ℕ) : DF (numerator N d r) (B N d r) :=
  csInf_mem (s := {s | DF (numerator N d r) s}) ⟨_, df_numerator N d r⟩

/-- The upper reduction in Theorem 3.4. -/
theorem global_of_numerator [NeZero N] (hr : Even r) (h : DF (numerator N d r) s) :
    EAC univ (attention N d r) (2*s+N) := by
  obtain ⟨c, hc, hd, hv⟩ := h
  let scoreQK := fun (z : Data (Rows N d ⊕ Rows N d)) i j =>
    ∑ k : Fin d, z (.inl (i,k)) * z (.inr (j,k))
  have hnum : ∀ z i, c.value z i = ∑ j, expTaylor r (scoreQK (z ∘ Sum.inl) i j) * z (.inr j) :=
    fun z i => congrFun (hv z trivial).2 i
  obtain ⟨hs,hrg,he⟩ := compileNormalizedAttention_spec hr c (hd rfl) scoreQK hnum
  exact ⟨_, hs.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _), by simp,
    fun z _ => ⟨hrg z, funext (he z)⟩⟩

theorem C_attained [NeZero N] (hr : Even r) (d : ℕ) : EAC univ (attention N d r) (C N d r) :=
  csInf_mem (s := {s | EAC univ (attention N d r) s}) ⟨_, global_of_numerator hr (B_attained N d r)⟩

/-- One fixed constant for all dimensions, base points and regular neighborhoods. -/
def simulationFactor (r : ℕ) := 2 + jetCost (2*r+1) * (18+2*taylorCost r) + 2*(2*r+2)

theorem local_to_polynomial {U : Set (Data (Inputs N d))} (hN : 2 ≤ N)
    (hr : Even r) (hr' : 1 ≤ r) (ho : IsOpen U) (hu : U.Nonempty)
    (hc : EAC U (attention N d r) s) :
    DF (numerator N d r) (simulationFactor r * s) := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨b,hb⟩ := hu
  have hcard := attention_fanin hN hr hr' (ho.mem_nhds hb) hc
  have hn : N ≤ 2*s := by omega
  have hw : recoveryCost N d r s ≤ (18+2*taylorCost r)*s := by
    have ht := Nat.mul_le_mul_right (taylorCost r) hn
    unfold recoveryCost
    nlinarith
  obtain ⟨V,hV,hc'⟩ := recover_local_numerator hr ho hb hc
  apply (local_polynomial_simulation b hV hc' (D := 2*r+1) (fun i => numerator_degree i)).mono
  rw [simulationFactor, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (jetCost _) _ _,
    Fintype.card_fin, show Fintype.card (Inputs N d) = 2*(N*d)+N by simp [Inputs, Rows, two_mul]]
  apply Nat.add_le_add (Nat.add_le_add hcard (Nat.mul_le_mul_left _ hw))
  exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)

/-- Copying only the values into a numerator circuit leaves the sum of all
values at every output. This absorbs the final N divisions even when d is zero. -/
theorem numerator_value_cost (hN : 2 ≤ N) (h : DF (numerator N d r) s) : N ≤ 2*s := by
  letI : NeZero N := ⟨by omega⟩
  let z : Data (Fin N) → Data (Inputs N d) := fun v => Sum.elim (fun _ => 0) v
  have hz : DF z 0 := by
    let p : Inputs N d → Formula (Fin N) := Sum.elim (fun _ => .scalar 0) Formula.read
    have hp : ∀ i, (p i).operations = 0 := fun i => by cases i <;> rfl
    have he := df_formula p
    simp only [hp, Finset.sum_const_zero] at he
    apply he.congr
    intro x i; cases i <;> rfl
  have hv : EAC univ (fun v : Data (Fin N) => fun _ : Fin N => ∑ j, v j) s := by
    have h' := hz.thenDo h
    rw [zero_add] at h'
    apply (h'.asEAC _).congr
    intro v i
    simp [numerator, readout, score, z, qPort, kPort, vPort]
  have H := fanin_bound (b := (0 : Data (Fin N))) univ_mem hv
  rw [Fintype.card_fin] at H
  apply H
  · intro i
    exact (LineDegree.total Finset.univ (fun j (v : Data (Fin N)) => v j)
      (D := 1) (fun j _ => LineDegree.coord j)).analytic
  · intro i j
    refine ⟨fun _ => 1, ?_⟩
    have hn : 1 < (N:ℝ) := by exact_mod_cast hN
    simpa using hn.ne'
  · intro i
    refine ⟨0, fun j => if j=i then 1 else 0, fun _ => 0, ?_, ?_⟩
    · intro j hji; simp [hji]
    · simp

/-- Theorem 3.4. The local bound holds even without connectedness. -/
theorem circuit_comparison (hN : 2 ≤ N) (hr : Even r) (hr' : 1 ≤ r) (d : ℕ) :
    (∀ (U : Set (Data (Inputs N d))) (s : ℕ), IsOpen U → U.Nonempty →
      EAC U (attention N d r) s → B N d r ≤ simulationFactor r * s) ∧
    EAC univ (attention N d r) (2*B N d r+N) ∧
    B N d r ≤ simulationFactor r * C N d r ∧
    C N d r ≤ 2*B N d r+N ∧ C N d r ≤ 4*B N d r := by
  letI : NeZero N := ⟨by omega⟩
  have hupper := global_of_numerator hr (B_attained N d r)
  have hcost : C N d r ≤ 2*B N d r+N := minimumEAC_le hupper
  have hn := numerator_value_cost hN (B_attained N d r)
  exact ⟨fun _ _ ho hu hc => minimumDF_le (local_to_polynomial hN hr hr' ho hu hc),
    hupper, minimumDF_le (local_to_polynomial hN hr hr' isOpen_univ univ_nonempty (C_attained hr d)),
    hcost, by omega⟩

end MatrixComplexity.ExactPolynomialAttention
