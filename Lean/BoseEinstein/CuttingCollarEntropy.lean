import BoseEinstein.FockNumberEntropy
import BoseEinstein.IdealGas

/-!
# Entropy cost of the discarded particles

A geometric particle number and independent free Fourier modes give a
reference distribution on the labelled sectors. Its entropy inequality
costs only the mean discarded number times the logarithm of the
one-particle heat trace, plus a constant.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private def collarFourierWeight (L : SideLength) (T : Temperature) (k : Mode) : ℝ :=
  oneParticleBoltzmannWeight L T k / oneParticleHeatTrace L T

/-- The reference probability of a particle number and its labelled modes. -/
def collarReferenceWeight (L : SideLength) (T : Temperature)
    (a : Σ n : ℕ, ModeAssignment n) : ℝ :=
  (1 / 2 : ℝ) ^ (a.1 + 1) * ∏ i, collarFourierWeight L T (a.2 i)

private theorem collarFourierWeight_pos (L : SideLength) (T : Temperature) (k : Mode) :
    0 < collarFourierWeight L T k :=
  div_pos (Real.exp_pos _) (oneParticleHeatTrace_pos L T)

private theorem hasSum_collarFourierWeight (L : SideLength) (T : Temperature) :
    HasSum (collarFourierWeight L T) 1 := by
  have h : HasSum (collarFourierWeight L T)
      (oneParticleHeatTrace L T / oneParticleHeatTrace L T) :=
    (summable_oneParticleBoltzmannWeight L T).hasSum.div_const (oneParticleHeatTrace L T)
  rwa [div_self (oneParticleHeatTrace_pos L T).ne'] at h

private theorem hasSum_collarReferenceModes (L : SideLength) (T : Temperature) (n : ℕ) :
    HasSum (fun k : ModeAssignment n ↦ ∏ i, collarFourierWeight L T (k i)) 1 := by
  let f := collarFourierWeight L T
  have hF (k : Mode) : 0 ≤ f k := (collarFourierWeight_pos L T k).le
  let p (k : ModeAssignment n) := ∏ i, f (k i)
  have hp (k : ModeAssignment n) : 0 ≤ p k := Finset.prod_nonneg (fun i _ ↦ hF (k i))
  have h₁ : (∑' k, ENNReal.ofReal (f k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hF (hasSum_collarFourierWeight L T).summable,
      (hasSum_collarFourierWeight L T).tsum_eq, ENNReal.ofReal_one]
  have hP : (∑' k, ENNReal.ofReal (p k)) = 1 := by
    calc
      _ = ∑' k : ModeAssignment n, ∏ i, ENNReal.ofReal (f (k i)) :=
        tsum_congr (fun k ↦ ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hF (k i)))
      _ = ∏ _ : Fin n, ∑' k, ENNReal.ofReal (f k) :=
        tsum_fintype_prod_ennreal (fun _ k ↦ ENNReal.ofReal (f k)) (fun _ ↦ measurable_of_countable _)
      _ = 1 := by simp only [h₁, Finset.prod_const_one]
  have h := ENNReal.hasSum_toReal (f := fun k ↦ ENNReal.ofReal (p k)) (hP ▸ ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), hP, ENNReal.toReal_one] at h
  simpa only [ENNReal.toReal_ofReal (hp _)] using h

theorem hasSum_collarReferenceWeight (L : SideLength) (T : Temperature) :
    HasSum (collarReferenceWeight L T) 1 := by
  let g (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  have hG : HasSum g 1 := by
    have h := (hasSum_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2)
    convert h using 1
    · funext n
      exact pow_succ _ _
    · norm_num
  have hS (n : ℕ) : HasSum (fun k : ModeAssignment n ↦ collarReferenceWeight L T ⟨n, k⟩) (g n) := by
    change HasSum (fun k : ModeAssignment n ↦ g n * ∏ i, collarFourierWeight L T (k i)) (g n)
    simpa only [mul_one] using (hasSum_collarReferenceModes L T n).mul_left (g n)
  have hP (a : Σ n : ℕ, ModeAssignment n) : 0 ≤ collarReferenceWeight L T a :=
    mul_nonneg (by positivity : 0 ≤ g a.1)
      (Finset.prod_nonneg (fun i _ ↦ (collarFourierWeight_pos L T (a.2 i)).le))
  have hF : Summable (collarReferenceWeight L T) :=
    (summable_sigma_of_nonneg hP).2
      ⟨fun n ↦ (hS n).summable, by simpa only [(hS _).tsum_eq] using hG.summable⟩
  exact hG.sigma_of_hasSum hS hF

theorem collarReferenceWeight_pos (L : SideLength) (T : Temperature)
    (a : Σ n : ℕ, ModeAssignment n) : 0 < collarReferenceWeight L T a :=
  mul_pos (by positivity) (Finset.prod_pos (fun i _ ↦ collarFourierWeight_pos L T (a.2 i)))

theorem neg_log_collarReferenceWeight (L : SideLength) (T : Temperature)
    (a : Σ n : ℕ, ModeAssignment n) :
    -Real.log (collarReferenceWeight L T a) = Real.log 2 +
      (a.1 : ℝ) * Real.log (2 * oneParticleHeatTrace L T) +
        occupationKineticEnergy L (assignmentOccupation a.2) / T.val := by
  let Q := oneParticleHeatTrace L T
  have hQ : 0 < Q := oneParticleHeatTrace_pos L T
  unfold collarReferenceWeight
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun i _ ↦
      (collarFourierWeight_pos L T (a.2 i)).ne')),
    Real.log_pow, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub, Real.log_prod (fun i _ ↦ (collarFourierWeight_pos L T (a.2 i)).ne')]
  have hMode (k : Mode) : Real.log (collarFourierWeight L T k) =
      -momentumNorm L k ^ 2 / T.val - Real.log Q := by
    unfold collarFourierWeight oneParticleBoltzmannWeight
    rw [Real.log_div (Real.exp_ne_zero _) hQ.ne', Real.log_exp]
  simp_rw [hMode]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hQ.ne', occupationKineticEnergy_assignment,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem negMulLog_le_reference {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ p * -Real.log q + q - p := by
  by_cases hz : p = 0
  · simpa only [hz, Real.negMulLog, neg_zero, zero_mul, zero_add, sub_zero] using hq.le
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq (lt_of_le_of_ne hp (Ne.symm hz)))) hp
  rw [Real.log_div hq.ne' hz, show p * (q / p - 1) = q - p by field_simp [hz]] at h
  unfold Real.negMulLog
  linarith only [h]

/-- Bound the entropy of any discarded-output Fourier distribution with
finite mean number and kinetic energy. The reference uses the full torus. -/
theorem cuttingCollar_entropy_le_energy_and_number (L : SideLength) (T : Temperature)
    (p : (Σ n : ℕ, ModeAssignment n) → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    {m E : ℝ} (hM : HasSum (fun a ↦ p a * (a.1 : ℝ)) m)
    (hE : HasSum (fun a ↦ p a * occupationKineticEnergy L (assignmentOccupation a.2)) E) :
    Summable (fun a ↦ Real.negMulLog (p a)) ∧
      (∑' a, Real.negMulLog (p a)) ≤
        E / T.val + Real.log 2 + m * Real.log (2 * oneParticleHeatTrace L T) := by
  let q := collarReferenceWeight L T
  let A := Real.log (2 * oneParticleHeatTrace L T)
  let f (a : Σ n : ℕ, ModeAssignment n) := p a * -Real.log (q a) + q a - p a
  have hq (a : Σ n : ℕ, ModeAssignment n) : 0 < q a :=
    mul_pos (by positivity) (Finset.prod_pos (fun i _ ↦ collarFourierWeight_pos L T (a.2 i)))
  have hF : HasSum f (E / T.val + Real.log 2 + m * A) := by
    have h := ((((hE.div_const T.val).add (hP.mul_right (Real.log 2))).add
      (hM.mul_right A)).add (hasSum_collarReferenceWeight L T)).sub hP
    convert h using 1
    · funext a
      change p a * -Real.log (collarReferenceWeight L T a) + q a - p a =
        p a * occupationKineticEnergy L (assignmentOccupation a.2) / T.val +
          p a * Real.log 2 + p a * (a.1 : ℝ) * A + q a - p a
      rw [neg_log_collarReferenceWeight]
      dsimp only [A]
      ring
    · ring
  have hB (a : Σ n : ℕ, ModeAssignment n) : Real.negMulLog (p a) ≤ f a :=
    negMulLog_le_reference (hp a) (hq a)
  have h₀ (a : Σ n : ℕ, ModeAssignment n) : 0 ≤ Real.negMulLog (p a) :=
    Real.negMulLog_nonneg (hp a) (le_hasSum hP a (fun x _ ↦ hp x))
  have hS := hF.summable.of_nonneg_of_le h₀ hB
  exact ⟨hS, hasSum_le hB hS.hasSum hF⟩

end
end BoseEinstein
