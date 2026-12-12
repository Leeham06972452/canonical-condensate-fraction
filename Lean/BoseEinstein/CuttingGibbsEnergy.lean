import BoseEinstein.AdjacentFreeEnergyThermodynamic
import BoseEinstein.PartitionLowerEntropy

/-!
# Gibbs mean energy and comparison between two temperatures

Boltzmann weights at twice the temperature bound the canonical energy
moment. Jensen's inequality then compares a colder partition trace to
a reference trace at a higher temperature.
-/

namespace BoseEinstein

noncomputable section

/-- The normalized Boltzmann weight of an energy eigenstate. -/
def gibbsEnergyWeight {ι : Type*} (energy : ι → ℝ) (T : Temperature) (i : ι) : ℝ :=
  boltzmannWeight energy T i / partitionFunction energy T

/-- The canonical mean of a discrete energy spectrum. -/
def spectralCanonicalMeanEnergy {ι : Type*} (energy : ι → ℝ) (T : Temperature) : ℝ :=
  ∑' i, energy i * gibbsEnergyWeight energy T i

theorem hasSum_gibbsEnergyWeight {ι : Type*} (energy : ι → ℝ) (T : Temperature)
    (hZ : 0 < partitionFunction energy T) (hS : Summable (boltzmannWeight energy T)) :
    HasSum (gibbsEnergyWeight energy T) 1 := by
  have h := hS.hasSum.div_const (partitionFunction energy T)
  change HasSum (gibbsEnergyWeight energy T) (partitionFunction energy T / partitionFunction energy T) at h
  rwa [div_self hZ.ne'] at h

theorem summable_gibbsEnergyMoment {ι : Type*} (energy : ι → ℝ) (T : Temperature)
    (hE : ∀ i, 0 ≤ energy i) (hZ : 0 < partitionFunction energy T)
    (hS : Summable (boltzmannWeight energy (doubleTemperature T))) :
    Summable (fun i ↦ energy i * gibbsEnergyWeight energy T i) := by
  let T₂ := doubleTemperature T
  let Z := partitionFunction energy T
  have hPoint (i : ι) : energy i * gibbsEnergyWeight energy T i ≤
      (2 * T.val / Z) * boltzmannWeight energy T₂ i := by
    let x := energy i / (2 * T.val)
    have hExp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hW : gibbsEnergyWeight energy T i = Real.exp (-2 * x) / Z := by
      unfold gibbsEnergyWeight boltzmannWeight x
      congr 2
      ring
    have hW₂ : boltzmannWeight energy T₂ i = Real.exp (-x) := by
      change Real.exp (-energy i / (2 * T.val)) = Real.exp (-x)
      rw [neg_div]
    rw [hW, hW₂]
    calc
      _ = (2 * T.val / Z) * (x * Real.exp (-2 * x)) := by dsimp only [x]; field_simp [T.property.ne']
      _ ≤ (2 * T.val / Z) * (Real.exp x * Real.exp (-2 * x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _))
          (div_nonneg (mul_nonneg (by norm_num) T.property.le) hZ.le)
      _ = _ := by rw [← Real.exp_add, show x + -2 * x = -x by ring]
  exact (hS.mul_left (2 * T.val / Z)).of_nonneg_of_le
    (fun i ↦ mul_nonneg (hE i) (div_nonneg (boltzmannWeight_pos _ _ _).le hZ.le)) hPoint

set_option maxHeartbeats 650000 in
theorem spectralCanonicalMeanEnergy_le_log_partition_double_sub {ι : Type*}
    (energy : ι → ℝ) (T : Temperature) (hE : ∀ i, 0 ≤ energy i)
    (hZ : 0 < partitionFunction energy T) (hZ₂ : 0 < partitionFunction energy (doubleTemperature T))
    (hS : Summable (boltzmannWeight energy T))
    (hS₂ : Summable (boltzmannWeight energy (doubleTemperature T))) :
    spectralCanonicalMeanEnergy energy T ≤
      2 * T.val * (Real.log (partitionFunction energy (doubleTemperature T)) -
        Real.log (partitionFunction energy T)) := by
  let Z := partitionFunction energy T
  let Z₂ := partitionFunction energy (doubleTemperature T)
  let p := gibbsEnergyWeight energy T
  let A := spectralCanonicalMeanEnergy energy T
  have hp (i : ι) : 0 ≤ p i := div_nonneg (boltzmannWeight_pos _ _ _).le hZ.le
  have hP : HasSum p 1 := hasSum_gibbsEnergyWeight energy T hZ hS
  have hM : HasSum (fun i ↦ energy i * p i) A := (summable_gibbsEnergyMoment energy T hE hZ hS₂).hasSum
  have hA : HasSum (fun i ↦ -(energy i) * p i) (-A) :=
    hM.neg.congr_fun (fun i ↦ by ring)
  have hW (i : ι) : boltzmannWeight (fun i ↦ -energy i) (doubleTemperature T) i * p i =
      boltzmannWeight energy (doubleTemperature T) i / Z := by
    unfold p gibbsEnergyWeight boltzmannWeight doubleTemperature
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hS' : Summable (fun i ↦ boltzmannWeight (fun i ↦ -energy i) (doubleTemperature T) i * p i) :=
    (hS₂.div_const Z).congr (fun i ↦ (hW i).symm)
  have hJ := exp_neg_div_le_weighted_sum (doubleTemperature T) (fun i ↦ -energy i) p hp hP hA le_rfl hS'
  simp_rw [hW] at hJ
  have hSum : (∑' i, boltzmannWeight energy (doubleTemperature T) i / Z) = Z₂ / Z :=
    (hS₂.hasSum.div_const Z).tsum_eq
  rw [hSum] at hJ
  have hJ' := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp, Real.log_div hZ₂.ne' hZ.ne', neg_neg] at hJ'
  change A / (2 * T.val) ≤ _ at hJ'
  exact ((div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) T.property)).mp hJ').trans_eq (mul_comm _ _)

set_option maxHeartbeats 650000 in
theorem spectralFreeEnergy_le_reference_meanEnergy {ι : Type*} (energy : ι → ℝ)
    (T R : Temperature) (hE : ∀ i, 0 ≤ energy i)
    (hZ : 0 < partitionFunction energy T) (hR : 0 < partitionFunction energy R)
    (hS : Summable (boltzmannWeight energy T)) (hSR : Summable (boltzmannWeight energy R))
    (hSR₂ : Summable (boltzmannWeight energy (doubleTemperature R))) :
    -T.val * Real.log (partitionFunction energy T) ≤
      (T.val / R.val) * (-R.val * Real.log (partitionFunction energy R)) +
        (1 - T.val / R.val) * spectralCanonicalMeanEnergy energy R := by
  let p := gibbsEnergyWeight energy R
  let A := spectralCanonicalMeanEnergy energy R
  let k := 1 - T.val / R.val
  let Z := partitionFunction energy T
  let ZR := partitionFunction energy R
  have hp (i : ι) : 0 ≤ p i := div_nonneg (boltzmannWeight_pos _ _ _).le hR.le
  have hP : HasSum p 1 := hasSum_gibbsEnergyWeight energy R hR hSR
  have hM : HasSum (fun i ↦ energy i * p i) A := (summable_gibbsEnergyMoment energy R hE hR hSR₂).hasSum
  have hA : HasSum (fun i ↦ (k * energy i) * p i) (k * A) :=
    (hM.mul_left k).congr_fun (fun i ↦ by ring)
  have hW (i : ι) : boltzmannWeight (fun i ↦ k * energy i) T i * p i =
      boltzmannWeight energy T i / ZR := by
    unfold p gibbsEnergyWeight boltzmannWeight k
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    field_simp [T.property.ne', R.property.ne']
    ring
  have hS' : Summable (fun i ↦ boltzmannWeight (fun i ↦ k * energy i) T i * p i) :=
    (hS.div_const ZR).congr (fun i ↦ (hW i).symm)
  have hJ := exp_neg_div_le_weighted_sum T (fun i ↦ k * energy i) p hp hP hA le_rfl hS'
  simp_rw [hW] at hJ
  have hSum : (∑' i, boltzmannWeight energy T i / ZR) = Z / ZR :=
    (hS.hasSum.div_const ZR).tsum_eq
  rw [hSum] at hJ
  have hJ' := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp, Real.log_div hZ.ne' hR.ne'] at hJ'
  have h := (div_le_iff₀ T.property).mp hJ'
  change -T.val * Real.log Z ≤ (T.val / R.val) * (-R.val * Real.log ZR) + k * A
  have hTR : T.val / R.val * R.val = T.val := div_mul_cancel₀ _ R.property.ne'
  rw [← mul_assoc, mul_neg, hTR]
  linarith

/-- Mean energy in the physical canonical Gibbs state. -/
def canonicalMeanEnergy (b : Box) (v : Interaction) (T : Temperature) : ℝ :=
  match v with
  | .bounded w => spectralCanonicalMeanEnergy (boundedEigenenergy b w) T
  | .hardSphere a => spectralCanonicalMeanEnergy (hardSphereEigenenergy b a) T

theorem canonicalMeanEnergy_le_doubleFreeEnergy (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalMeanEnergy b v T ≤ 2 * canonicalFreeEnergy b v T -
      canonicalFreeEnergy b v (doubleTemperature T) := by
  have hZ₂ := interactionPartitionFunction_pos_of_pos b v T (doubleTemperature T) hZ
  have hAlg : 2 * T.val * (Real.log (interactionPartitionFunction b v (doubleTemperature T)) -
      Real.log (interactionPartitionFunction b v T)) =
      2 * canonicalFreeEnergy b v T - canonicalFreeEnergy b v (doubleTemperature T) := by
    unfold canonicalFreeEnergy doubleTemperature
    ring
  rw [← hAlg]
  cases v with
  | bounded w =>
    exact spectralCanonicalMeanEnergy_le_log_partition_double_sub _ T (boundedEigenenergy_nonneg b w)
      hZ hZ₂ (boundedBoltzmannTrace b w T).1 (boundedBoltzmannTrace b w (doubleTemperature T)).1
  | hardSphere a =>
    exact spectralCanonicalMeanEnergy_le_log_partition_double_sub _ T (hardSphereEigenenergy_nonneg b a)
      hZ hZ₂ (hardSphereBoltzmannTrace b a T).1 (hardSphereBoltzmannTrace b a (doubleTemperature T)).1

theorem canonicalFreeEnergy_le_reference_meanEnergy (b : Box) (v : Interaction) (T R : Temperature)
    (hR : 0 < interactionPartitionFunction b v R) :
    canonicalFreeEnergy b v T ≤
      (T.val / R.val) * canonicalFreeEnergy b v R + (1 - T.val / R.val) * canonicalMeanEnergy b v R := by
  have hZ := interactionPartitionFunction_pos_of_pos b v R T hR
  cases v with
  | bounded w =>
    exact spectralFreeEnergy_le_reference_meanEnergy _ T R (boundedEigenenergy_nonneg b w) hZ hR
      (boundedBoltzmannTrace b w T).1 (boundedBoltzmannTrace b w R).1 (boundedBoltzmannTrace b w (doubleTemperature R)).1
  | hardSphere a =>
    exact spectralFreeEnergy_le_reference_meanEnergy _ T R (hardSphereEigenenergy_nonneg b a) hZ hR
      (hardSphereBoltzmannTrace b a T).1 (hardSphereBoltzmannTrace b a R).1 (hardSphereBoltzmannTrace b a (doubleTemperature R)).1

end
end BoseEinstein
