import BoseEinstein.IdealAnnulusSpectralEntropy
import BoseEinstein.IdealAnnulusPartition
import BoseEinstein.CanonicalLaw
import BoseEinstein.PartitionLowerEntropy
import BoseEinstein.TraceFromEigen

/-!
# The free-energy estimate for measured relative entropy

Measuring in the occupation basis increases the entropy while preserving
the expectation of the free kinetic energy. The nonnegative interaction
then bounds the measured relative entropy by the scaled free-energy gap.
-/

namespace BoseEinstein

open MeasureTheory InformationTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

private theorem summable_scaledEnergy_boltzmannWeight {ι : Type*} (energy : ι → ℝ)
    (T : Temperature) (hE : ∀ i, 0 ≤ energy i)
    (hHot : Summable (boltzmannWeight energy (doubleTemperature T))) :
    Summable (fun i ↦ boltzmannWeight energy T i * (energy i / T.val)) := by
  let e (i : ι) := energy i / T.val
  have he (i : ι) : 0 ≤ e i := div_nonneg (hE i) T.property.le
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (boltzmannWeight_pos _ _ _).le (he i))
    (fun i ↦ ?_) (hHot.mul_left 2)
  have hhot (i : ι) : boltzmannWeight energy (doubleTemperature T) i = Real.exp (-e i / 2) := by
    unfold boltzmannWeight doubleTemperature e
    congr 1
    ring
  have hsmall : e i / 2 ≤ Real.exp (e i / 2) := by linarith [Real.add_one_le_exp (e i / 2)]
  calc
    _ = 2 * ((e i / 2) * Real.exp (-e i)) := by
      dsimp only [e, boltzmannWeight]
      ring_nf
    _ ≤ 2 * (Real.exp (e i / 2) * Real.exp (-e i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)) (by norm_num)
    _ = _ := by rw [← Real.exp_add, hhot, show e i / 2 + -e i = -e i / 2 by ring]

/-- The KL bound for measured spectral data against a reference having the
free kinetic Boltzmann atom weights times a common normalization. -/
theorem spectralOccupation_measuredKL_le_freeEnergy_gap {ι : Type*} [Nonempty ι]
    (b : Box) (T : Temperature) (energy : ι → ℝ) (ψ : ι → BosonicL2 b) (hψ : Orthonormal ℂ ψ)
    (hSum : Summable (boltzmannWeight energy T))
    (hHot : Summable (boltzmannWeight energy (doubleTemperature T)))
    (hMean : ∀ i, ∃ e,
      HasSum (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr (ψ i) n‖ ^ 2) e ∧
        e ≤ energy i)
    (ν : Measure (Mode → ℕ)) [IsProbabilityMeasure ν] (C : ℝ)
    (hν : ∀ n : Occupation b.particles,
      ν.real {n.modeCounts} = Real.exp (-(occupationKineticEnergy b.side n / T.val + C))) :
    let μ := (spectralOccupationDistribution (occupationBasis b) energy ψ hψ T hSum :
      Measure (Occupation b.particles)).map Occupation.modeCounts
    klDiv μ ν ≠ ⊤ ∧ (klDiv μ ν).toReal ≤ C - Real.log (partitionFunction energy T) := by
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let Z := partitionFunction energy T
  have hZ : 0 < Z := partitionFunction_pos energy T hSum
  let μ₀ := (spectralOccupationDistribution (occupationBasis b) energy ψ hψ T hSum :
    Measure (Occupation b.particles))
  let p (i : ι) := boltzmannWeight energy T i / Z
  let q (n : Occupation b.particles) := μ₀.real {n}
  let A (i : ι) (n : Occupation b.particles) := ‖(occupationBasis b).repr (ψ i) n‖ ^ 2
  let E (i : ι) := energy i / T.val
  let K (n : Occupation b.particles) := occupationKineticEnergy b.side n / T.val
  have hK₀ (n : Occupation b.particles) : 0 ≤ occupationKineticEnergy b.side n := by
    rw [occupationKineticEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hK (n : Occupation b.particles) : 0 ≤ K n := div_nonneg (hK₀ n) T.property.le
  have hA (i : ι) (n : Occupation b.particles) : 0 ≤ A i n := sq_nonneg _
  have hp (i : ι) : 0 < p i := div_pos (boltzmannWeight_pos energy T i) hZ
  have hpS : HasSum p 1 := by
    have h := hSum.hasSum.div_const Z
    change HasSum p (Z / Z) at h
    rwa [div_self hZ.ne'] at h
  have hp₁ (i : ι) : p i ≤ 1 := le_hasSum hpS i (fun j _ ↦ (hp j).le)
  have hq₀ (n : Occupation b.particles) : 0 ≤ q n := measureReal_nonneg
  have hq₁ (n : Occupation b.particles) : q n ≤ 1 := measureReal_le_one
  have hRows (i : ι) : HasSum (A i) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((occupationBasis b).repr (ψ i))
    simpa [A, Real.rpow_two, hψ.norm_eq_one i] using h
  have hcol (n : Occupation b.particles) (s : Finset ι) : ∑ i ∈ s, A i n ≤ 1 := by
    simp_rw [A, HilbertBasis.repr_apply_apply, norm_inner_symm (𝕜 := ℂ) ((occupationBasis b) n)]
    exact (hψ.sum_inner_products_le ((occupationBasis b) n)).trans_eq
      (by rw [(occupationBasis b).orthonormal.norm_eq_one n, one_pow])
  have hCols (n : Occupation b.particles) :
      Summable (fun i ↦ A i n) ∧ (∑' i, A i n) ≤ 1 := by
    have h := summable_of_sum_le (fun i ↦ hA i n) (hcol n)
    exact ⟨h, h.tsum_le_of_sum_le (hcol n)⟩
  have hMix (n : Occupation b.particles) : HasSum (fun i ↦ p i * A i n) (q n) := by
    have h₀ (i : ι) : 0 ≤ p i * A i n := mul_nonneg (hp i).le (hA i n)
    have hS : Summable (fun i ↦ p i * A i n) := hpS.summable.of_nonneg_of_le h₀ fun i ↦
      mul_le_of_le_one_right (hp i).le (le_hasSum (hRows i) n (fun j _ ↦ hA i j))
    have hQ : μ₀ {n} = ENNReal.ofReal (∑' i, p i * A i n) := by
      rw [spectralOccupationDistribution_singleton, ENNReal.ofReal_tsum_of_nonneg h₀ hS]
      apply tsum_congr
      intro i
      rw [ENNReal.ofReal_mul (hp i).le]
      dsimp only [p, A, Z]
      rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
    have hreal : q n = ∑' i, p i * A i n := by
      rw [show q n = (μ₀ {n}).toReal from rfl, hQ, ENNReal.toReal_ofReal (tsum_nonneg h₀)]
    rw [hreal]
    exact hS.hasSum
  have hMean' (i : ι) : ∃ e, HasSum (fun n ↦ K n * A i n) e ∧ e ≤ E i := by
    obtain ⟨e, he, hi⟩ := hMean i
    refine ⟨e / T.val, (he.div_const T.val).congr_fun (fun n ↦ ?_),
      (div_le_div_iff_of_pos_right T.property).2 hi⟩
    dsimp only [K, A]
    ring
  have hE₀ (i : ι) : 0 ≤ energy i := by
    obtain ⟨e, he, hle⟩ := hMean i
    exact (he.tsum_eq ▸ tsum_nonneg (fun n ↦ mul_nonneg (hK₀ n) (hA i n))).trans hle
  have hEw : Summable (fun i ↦ p i * E i) := by
    refine ((summable_scaledEnergy_boltzmannWeight energy T hE₀ hHot).div_const Z).congr (fun i ↦ ?_)
    dsimp only [p, E]
    ring
  have ⟨hKSum, hKLe⟩ :=
    expectation_le_of_measurement_matrix p q A K E (fun i ↦ (hp i).le) hq₀ hA hK hMix hMean' hEw
  have hqS : Summable q := summable_referenceAtomMass μ₀ (Function.injective_id (α := Occupation b.particles))
  have hqOne : ∑' n, q n = 1 := by
    simpa only [q, smul_eq_mul, mul_one, integral_const, probReal_univ] using
      (integral_countable (integrable_const (μ := μ₀) (1 : ℝ))).symm
  have hqU : Summable (fun n ↦ q n * (K n + C)) := by
    simp_rw [mul_add]
    exact hKSum.add (hqS.mul_right C)
  have hinj : Function.Injective (Occupation.modeCounts (N := b.particles)) := by
    intro n n' h
    cases n
    cases n'
    congr
    exact Finsupp.ext (congrFun h)
  obtain ⟨hEntropyQ, hfinite, hKL⟩ :=
    klDiv_map_eq_crossEntropy_sub_shannon μ₀ ν Occupation.modeCounts Measurable.of_discrete hinj
      (fun n ↦ K n + C) hν hqU
  have hSpectralEntropy (i : ι) : Real.negMulLog (p i) = p i * E i + p i * Real.log Z := by
    have hlog : Real.log (p i) = -E i - Real.log Z := by
      dsimp only [p, E, boltzmannWeight]
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, neg_div]
    rw [Real.negMulLog, hlog]
    ring
  have hEntropyP : Summable (fun i ↦ Real.negMulLog (p i)) := by
    simp_rw [hSpectralEntropy]
    exact hEw.add (hpS.summable.mul_right _)
  have hShannon := shannonEntropy_le_of_measurement_matrix p q A
    (fun i ↦ (hp i).le) hp₁ hq₀ hq₁ hA hRows hCols hMix hEntropyP hEntropyQ
  have hsP : (∑' i, Real.negMulLog (p i)) = (∑' i, p i * E i) + Real.log Z := by
    simp_rw [hSpectralEntropy]
    rw [hEw.tsum_add (hpS.summable.mul_right _), hpS.summable.tsum_mul_right, hpS.tsum_eq, one_mul]
  have hsU : (∑' n, q n * (K n + C)) = (∑' n, q n * K n) + C := by
    simp_rw [mul_add]
    rw [hKSum.tsum_add (hqS.mul_right _), hqS.tsum_mul_right, hqOne, one_mul]
  refine ⟨hfinite, ?_⟩
  change (klDiv (μ₀.map Occupation.modeCounts) ν).toReal ≤ _
  rw [hKL, hsU]
  linarith only [hShannon, hsP, hKLe]

/-- For the physical occupation measurement the rescaled massive ideal
reference KL is bounded above by the free-energy gap. -/
theorem canonicalMeasuredKL_le_freeEnergy_gap (b : Box) (v : Interaction) (T : Temperature)
    {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hadm : ∀ a, v = .hardSphere a → (hardSphereDomain b a.val).Nonempty) :
    let B := scaledBox hρ b
    let β := scaledInverseTemperature ρ T
    let D := klDiv (measuredModeCountLaw (canonicalOccupationLaw v) b T)
      (massiveIdealReference B.side (scaledInverseTemperature_pos hρ T).le hm.le)
    D ≠ ⊤ ∧ D.toReal ≤ β * m * (b.particles : ℝ) + massiveIdealLogPartition B.side β m -
      Real.log (interactionPartitionFunction b v T) := by
  let B := scaledBox hρ b
  let β := scaledInverseTemperature ρ T
  let ν := massiveIdealReference B.side (scaledInverseTemperature_pos hρ T).le hm.le
  let C := β * m * (b.particles : ℝ) + massiveIdealLogPartition B.side β m
  have hν (n : Occupation b.particles) :
      ν.real {n.modeCounts} = Real.exp (-(occupationKineticEnergy b.side n / T.val + C)) :=
    rescaledMassiveIdealReference_real_singleton b T hρ hm n
  cases v with
  | bounded v =>
    let _ := boundedEigenIndex_nonempty b v
    exact spectralOccupation_measuredKL_le_freeEnergy_gap b T (boundedEigenenergy b v)
      (boundedEigenbasis b v) (boundedEigenbasis b v).orthonormal
      (boundedBoltzmannTrace b v T).1 (boundedBoltzmannTrace b v (doubleTemperature T)).1
      (boundedEigenbasis_kineticExpectation_le b v) ν C hν
  | hardSphere a =>
    have ha := hadm a rfl
    let _ := hardSphereL2_nontrivial_of_domain_nonempty b ha
    let _ := hardSphereEigenIndex_nonempty b a
    have h := spectralOccupation_measuredKL_le_freeEnergy_gap b T (hardSphereEigenenergy b a)
      (hardSphereEigenvector b a) (orthonormal_hardSphereEigenvector b a)
      (hardSphereBoltzmannTrace b a T).1 (hardSphereBoltzmannTrace b a (doubleTemperature T)).1
      (fun i ↦ ⟨_, hardSphereEigenvector_kinetic_hasSum b a i, le_rfl⟩) ν C hν
    change let D := klDiv (measuredModeCountLaw (canonicalOccupationLaw (.hardSphere a)) b T) ν
      D ≠ ⊤ ∧ D.toReal ≤ C - Real.log (interactionPartitionFunction b (.hardSphere a) T)
    dsimp only [measuredModeCountLaw]
    rw [canonicalOccupationLaw_hardSphere_of_nonempty b a ha T]
    exact h

end
end BoseEinstein
