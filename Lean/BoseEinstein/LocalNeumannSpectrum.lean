import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Neumann modes of a cube

The cosine modes are indexed by three nonnegative frequencies. Their shifted
kinetic energies are bounded below by one and have finite sublevel sets.
-/

namespace BoseEinstein

noncomputable section

/-- Nonnegative wave numbers for a three-dimensional cube. -/
abbrev LocalNeumannIndex := Fin 3 → ℕ

/-- The unshifted Neumann kinetic energy on a cube of given side length. -/
def localNeumannKinetic (c l : ℝ) (k : LocalNeumannIndex) : ℝ :=
  c * ∑ j, (Real.pi * (k j : ℝ) / l) ^ 2

/-- The shifted one-particle energy used to control both number and kinetic energy. -/
def localNeumannEnergy (c l : ℝ) (k : LocalNeumannIndex) : ℝ :=
  1 + localNeumannKinetic c l k

theorem one_le_localNeumannEnergy {c l : ℝ} (hc : 0 ≤ c) (k : LocalNeumannIndex) :
    1 ≤ localNeumannEnergy c l k := by
  exact le_add_of_nonneg_right (mul_nonneg hc (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))

/-- Only finitely many one-particle modes lie below a finite energy threshold. -/
theorem finite_localNeumannEnergy_sublevel {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (E : ℝ) : {k : LocalNeumannIndex | localNeumannEnergy c l k ≤ E}.Finite := by
  classical
  let a : ℝ := c * (Real.pi / l) ^ 2
  have ha : 0 < a := mul_pos hc (sq_pos_of_pos (div_pos Real.pi_pos hl))
  obtain ⟨M, hM⟩ := exists_nat_gt (E / a)
  have hbound (k : LocalNeumannIndex) (hk : localNeumannEnergy c l k ≤ E)
      (j : Fin 3) : k j < M := by
    have hk₀ : a * ((k j : ℝ) ^ 2) ≤ localNeumannEnergy c l k := by
      have hterm : (Real.pi * (k j : ℝ) / l) ^ 2 ≤
          ∑ i : Fin 3, (Real.pi * (k i : ℝ) / l) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (Real.pi * (k i : ℝ) / l))
          (Finset.mem_univ j)
      calc
        a * (k j : ℝ) ^ 2 = c * (Real.pi * (k j : ℝ) / l) ^ 2 := by
          dsimp [a]
          ring
        _ ≤ localNeumannKinetic c l k := mul_le_mul_of_nonneg_left hterm hc.le
        _ ≤ localNeumannEnergy c l k := le_add_of_nonneg_left zero_le_one
    have hk₁ : (k j : ℝ) ≤ (k j : ℝ) ^ 2 := by
      by_cases hj : k j = 0
      · simp [hj]
      · have hj₁ : (1 : ℝ) ≤ k j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
        simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hj₁ (Nat.cast_nonneg (k j))
    exact_mod_cast (calc
      (k j : ℝ) ≤ (k j : ℝ) ^ 2 := hk₁
      _ ≤ E / a := (le_div_iff₀ ha).2 (by linarith [hk₀.trans hk])
      _ < M := hM)
  let S := {k : LocalNeumannIndex | localNeumannEnergy c l k ≤ E}
  let f (k : S) (j : Fin 3) : Fin M := ⟨k.val j, hbound k.val k.property j⟩
  have hf : Function.Injective f := by
    intro k q he
    apply Subtype.ext
    funext j
    exact congrArg (fun p : Fin 3 → Fin M ↦ (p j).val) he
  let : Finite S := Finite.of_injective f hf
  exact Set.toFinite S

/-- One real cosine factor on the interval with lower endpoint a. -/
def localNeumannCosine (a l : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos (Real.pi * (n : ℝ) / l * (t - a))

/-- A separable real Neumann eigenfunction, before normalization. -/
def localNeumannMode (o : Fin 3 → ℝ) (l : ℝ) (k : LocalNeumannIndex)
    (x : Fin 3 → ℝ) : ℝ :=
  ∏ j, localNeumannCosine (o j) l (k j) (x j)

theorem hasDerivAt_localNeumannCosine (a l : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (localNeumannCosine a l n)
      (-Real.sin (Real.pi * (n : ℝ) / l * (t - a)) * (Real.pi * (n : ℝ) / l)) t := by
  unfold localNeumannCosine
  simpa only [mul_one, id_eq] using
    (((hasDerivAt_id t).sub_const a).const_mul (Real.pi * (n : ℝ) / l)).cos

theorem deriv_localNeumannCosine (a l : ℝ) (n : ℕ) (t : ℝ) :
    deriv (localNeumannCosine a l n) t =
      -Real.sin (Real.pi * (n : ℝ) / l * (t - a)) * (Real.pi * (n : ℝ) / l) :=
  (hasDerivAt_localNeumannCosine a l n t).deriv

theorem deriv_localNeumannCosine_eq (a l : ℝ) (n : ℕ) :
    deriv (localNeumannCosine a l n) =
      fun t ↦ -Real.sin (Real.pi * (n : ℝ) / l * (t - a)) * (Real.pi * (n : ℝ) / l) :=
  funext (deriv_localNeumannCosine a l n)

theorem continuous_localNeumannCosine (a l : ℝ) (n : ℕ) :
    Continuous (localNeumannCosine a l n) := by
  unfold localNeumannCosine
  fun_prop

theorem continuous_deriv_localNeumannCosine (a l : ℝ) (n : ℕ) :
    Continuous (deriv (localNeumannCosine a l n)) := by
  rw [deriv_localNeumannCosine_eq]
  fun_prop

theorem deriv_deriv_localNeumannCosine (a l : ℝ) (n : ℕ) (t : ℝ) :
    deriv (deriv (localNeumannCosine a l n)) t =
      -(Real.pi * (n : ℝ) / l) ^ 2 * localNeumannCosine a l n t := by
  let w : ℝ := Real.pi * (n : ℝ) / l
  have hA : HasDerivAt (fun s : ℝ ↦ w * (s - a)) w t := by
    simpa only [mul_one, id_eq] using (((hasDerivAt_id t).sub_const a).const_mul w)
  have hB : deriv (fun s : ℝ ↦ -Real.sin (w * (s - a)) * w) t =
      -(Real.cos (w * (t - a)) * w) * w := (hA.sin.neg.mul_const w).deriv
  rw [deriv_localNeumannCosine_eq]
  change deriv (fun s ↦ -Real.sin (w * (s - a)) * w) t = _
  rw [hB]
  unfold localNeumannCosine
  change -(Real.cos (w * (t - a)) * w) * w = -w ^ 2 * Real.cos (w * (t - a))
  ring

/-- The left endpoint has zero normal derivative. -/
theorem deriv_localNeumannCosine_lower (a l : ℝ) (n : ℕ) :
    deriv (localNeumannCosine a l n) a = 0 := by
  simp [deriv_localNeumannCosine]

/-- The right endpoint has zero normal derivative. -/
theorem deriv_localNeumannCosine_upper (a : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    deriv (localNeumannCosine a l n) (a + l) = 0 := by
  rw [deriv_localNeumannCosine, add_sub_cancel_left, div_mul_cancel₀ _ hl.ne']
  rw [mul_comm Real.pi, Real.sin_nat_mul_pi, neg_zero, zero_mul]

private theorem localNeumannMode_update (o : Fin 3 → ℝ) (l : ℝ) (k : LocalNeumannIndex)
    (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    localNeumannMode o l k (Function.update x j t) =
      (∏ i ∈ Finset.univ.erase j, localNeumannCosine (o i) l (k i) (x i)) *
        localNeumannCosine (o j) l (k j) t := by
  rw [localNeumannMode, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The derivative vanishes on either face perpendicular to the indicated coordinate. -/
theorem deriv_localNeumannMode_face (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l)
    (k : LocalNeumannIndex) (x : Fin 3 → ℝ) (j : Fin 3) {t : ℝ}
    (ht : t = o j ∨ t = o j + l) :
    deriv (fun s ↦ localNeumannMode o l k (Function.update x j s)) t = 0 := by
  simp_rw [localNeumannMode_update]
  rw [deriv_const_mul]
  · rcases ht with rfl | rfl
    · rw [deriv_localNeumannCosine_lower, mul_zero]
    · rw [deriv_localNeumannCosine_upper _ hl, mul_zero]
  · exact (hasDerivAt_localNeumannCosine _ _ _ _).differentiableAt

private theorem deriv_deriv_localNeumannMode_coordinate (o : Fin 3 → ℝ) (l : ℝ)
    (k : LocalNeumannIndex) (x : Fin 3 → ℝ) (j : Fin 3) :
    deriv (deriv (fun t ↦ localNeumannMode o l k (Function.update x j t))) (x j) =
      -(Real.pi * (k j : ℝ) / l) ^ 2 * localNeumannMode o l k x := by
  let p := ∏ i ∈ Finset.univ.erase j, localNeumannCosine (o i) l (k i) (x i)
  have h₁ : deriv (fun t ↦ localNeumannMode o l k (Function.update x j t)) =
      fun t ↦ p * deriv (localNeumannCosine (o j) l (k j)) t := by
    funext t
    simp_rw [localNeumannMode_update]
    exact deriv_const_mul p (hasDerivAt_localNeumannCosine _ _ _ _).differentiableAt
  have h₂ : DifferentiableAt ℝ (deriv (localNeumannCosine (o j) l (k j))) (x j) := by
    rw [deriv_localNeumannCosine_eq]
    fun_prop
  rw [h₁, deriv_const_mul p h₂, deriv_deriv_localNeumannCosine]
  have hval := localNeumannMode_update o l k x j (x j)
  rw [Function.update_eq_self] at hval
  rw [hval]
  dsimp [p]
  ring

/-- The cosine modes solve the classical Neumann kinetic eigenvalue equation. -/
theorem localNeumannMode_eigen (o : Fin 3 → ℝ) (c l : ℝ)
    (k : LocalNeumannIndex) (x : Fin 3 → ℝ) :
    -c * (∑ j : Fin 3,
      deriv (deriv (fun t ↦ localNeumannMode o l k (Function.update x j t))) (x j)) =
      localNeumannKinetic c l k * localNeumannMode o l k x := by
  simp only [deriv_deriv_localNeumannMode_coordinate, neg_mul, Finset.sum_neg_distrib,
    ← Finset.sum_mul, localNeumannKinetic]
  ring

end

end BoseEinstein

