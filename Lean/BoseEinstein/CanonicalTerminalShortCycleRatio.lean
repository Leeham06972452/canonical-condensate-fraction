import BoseEinstein.LongProbeIdealCycleCount
import BoseEinstein.CanonicalTerminalScaledCycleReturns

/-! # The unperturbed fixed-length ratio from the physical Poisson comparison -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

open private sum_bathLoopMass from BoseEinstein.LongPathLowerBoundCycleDeletion

/-- At zero field the path partition in the cycle comparison is the
original canonical partition at that particle number. -/
theorem longProbe_fieldSectorPartition_zero (b : Box) (v : Interaction) (T : Temperature)
    (A : Set (Torus b.side)) (j : ℕ) :
    longProbe_fieldSectorPartition b v T A 0 j = interactionPartitionFunction (b.withParticles j) v T := by
  let B := b.withParticles j
  unfold longProbe_fieldSectorPartition longProbe_fieldPartition longProbe_weightedPathPartition
  simp only [longProbe_pathFieldWeight, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    lintegral_const, one_mul]
  change (((B.particles.factorial : ℝ≥0∞)⁻¹) *
    ∑ σ, fixedPermutationLoopMeasure B v (T.val⁻¹ / 2) σ univ).toReal = _
  rw [sum_bathLoopMass, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul,
    ENNReal.toReal_ofReal (interactionPartitionFunction_nonneg B v T)]

set_option maxHeartbeats 950000 in
/-- The canonical removal ratio at a fixed cycle length tends to one
from the zero-field physical comparison. The volume in the concentration
estimate can be the rescaled volume. -/
theorem tendsto_canonicalFixedCyclePartitionRatio_of_idealCyclePoisson
    {ι : Type*} {f : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (n : ℕ) (V mass normalization rate : ι → ℝ)
    (hVolume : Tendsto V f atTop) (hMass : Tendsto mass f (𝓝 0))
    (hMass₀ : ∀ᶠ i in f, 0 ≤ mass i) (hRate : Tendsto rate f (𝓝 0))
    (hNorm : Tendsto (fun i ↦ normalization i / V i) f (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hMean : ∀ᶠ i in f, c * V i ≤
      longProbe_freeCycleCoefficient (b i) (T i) (n + 1) * Real.exp (-(mass i * (n + 1 : ℕ))))
    (hZ : ∀ᶠ i in f, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hFit : ∀ᶠ i in f, n + 1 ≤ (b i).particles)
    (hIdealTop : ∀ᶠ i in f, longProbe_idealMassivePartition (b i) (T i) (mass i) (n + 1) ≠ ∞)
    (hLog : ∀ᶠ i in f, Real.log (longProbe_idealMassivePartition (b i) (T i) (mass i) (n + 1)).toReal +
      mass i * (b i).particles - Real.log (interactionPartitionFunction (b i) (v i) (T i)) ≤ normalization i)
    (hUpper : ∀ᶠ i in f, interactionPartitionFunction ((b i).withParticles ((b i).particles - (n + 1))) (v i) (T i) /
        interactionPartitionFunction (b i) (v i) (T i) ≤ Real.exp (rate i)) :
    Tendsto (fun i ↦ interactionPartitionFunction ((b i).withParticles ((b i).particles - (n + 1))) (v i) (T i) /
      interactionPartitionFunction (b i) (v i) (T i)) f (𝓝 1) := by
  let cycleMass (i : ι) := mass i * (n + 1 : ℕ)
  let μ (i : ι) := longProbe_freeCycleCoefficient (b i) (T i) (n + 1) * Real.exp (-cycleMass i)
  let ratio (i : ι) (_ : Unit) :=
    interactionPartitionFunction ((b i).withParticles ((b i).particles - (n + 1))) (v i) (T i) /
      interactionPartitionFunction (b i) (v i) (T i)
  have hLower (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∀ᶠ i in f, ∀ j,
      (1 - ε) * Real.exp (-cycleMass i) * (1 - Real.exp (normalization i - (ε ^ 2 / 4) * μ i)) ≤ ratio i j := by
    filter_upwards [hZ, hFit, hIdealTop, hLog, hMean, hVolume.eventually (eventually_gt_atTop (0 : ℝ))]
      with i hi hj hp hlog hμ hv _
    have hSame : (b i).withParticles (b i).particles = b i := by rcases b i with ⟨_, _⟩; rfl
    have hField : ∀ j, longProbe_fieldSectorPartition (b i) (v i) (T i) ∅ 0 j =
        interactionPartitionFunction ((b i).withParticles j) (v i) (T i) :=
      longProbe_fieldSectorPartition_zero (b i) (v i) (T i) ∅
    have hFull : 0 < longProbe_fieldSectorPartition (b i) (v i) (T i) ∅ 0 (b i).particles := by
      rwa [hField, hSame]
    have hNorm' : Real.log (longProbe_idealMassivePartition (b i) (T i) (mass i) (n + 1)).toReal +
        mass i * (b i).particles - Real.log (longProbe_fieldSectorPartition (b i) (v i) (T i) ∅ 0 (b i).particles) ≤
          normalization i := by rwa [hField, hSame]
    have hc' := pos_of_mul_pos_left ((mul_pos hc hv).trans_le hμ) (Real.exp_nonneg _)
    have hIdeal₀ := (zero_lt_one.trans_le (one_le_longProbe_idealMassivePartition (b i) (T i) (mass i) (n + 1))).ne'
    have hPoisson := longProbe_idealMassiveCycleCountLaw_eq_poisson (b i) (T i) (mass i) n hIdeal₀ hp
    have h := longProbe_fieldSectorPartitionRatio_ge (b i) (v i) (T i) MeasurableSet.empty (le_refl (0 : ℝ))
      (mass i) n (b i).particles hj hFull hIdeal₀ hp hc' hPoisson hε.le hε₁ hNorm'
    rw [hField, hField, hSame] at h
    exact h
  have hCycleMass : Tendsto cycleMass f (𝓝 0) := by
    simpa only [cycleMass, zero_mul] using hMass.mul_const ((n + 1 : ℕ) : ℝ)
  have hCycleMass₀ : ∀ᶠ i in f, 0 ≤ cycleMass i := hMass₀.mono fun _ hi ↦ mul_nonneg hi (by positivity)
  have h := eventually_uniform_longProbe_activePartitionRatio V μ normalization cycleMass rate ratio hVolume hc
    hMean hNorm hCycleMass hCycleMass₀ hRate hLower (hUpper.mono fun i hi _ ↦ hi)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (h ε hε).mono fun i hi ↦ by simpa only [Real.dist_eq] using hi ()

/-- Fixed length has an extensive Poisson mean in the density scale. The
mass fugacity is raised to the length of the removed cycle. -/
theorem tendsto_idealFixedCyclePoissonMean_div_densityVolume
    {ι : Type*} {f : Filter ι} (b : ι → Box) (T : ι → Temperature) (ρ mass : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hMass : Tendsto mass f (𝓝 0)) (n : ℕ) :
    Tendsto (fun i ↦ longProbe_freeCycleCoefficient (b i) (T i) (n + 1) *
        Real.exp (-(mass i * (n + 1 : ℕ))) / (ρ i * (b i).volume)) f
      (𝓝 (idealCycleCoefficient β n / (n + 1 : ℕ))) := by
  have hReturn := tendsto_scaledCycleReturn b T ρ hρ hβ hTemp hSideHeat n
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hMass.mul_const ((n + 1 : ℕ) : ℝ)).neg
  simp only [zero_mul, neg_zero, Real.exp_zero] at hExp
  have h := (hReturn.div_const ((n + 1 : ℕ) : ℝ)).mul hExp
  simp only [mul_one] at h
  refine h.congr ?_
  intro i
  unfold longProbe_freeCycleCoefficient
  change (freeTorusHeatKernel (b i).side ((n + 1 : ℕ) * (T i).val⁻¹) 0 0).toReal / ρ i /
    ((n + 1 : ℕ) : ℝ) * Real.exp (-(mass i * (n + 1 : ℕ))) = _
  field_simp [(hρ i).ne', (b i).volume_pos.ne', (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℝ) ≠ 0)]

set_option maxHeartbeats 1000000 in
/-- In the physical density scale the extensive Poisson-rate premise is
automatic at bounded positive limiting inverse temperature. The upper
comparison can be read from any window containing the requested length. -/
theorem tendsto_canonicalFixedCyclePartitionRatio_of_scaledPoisson
    {ι : Type*} {f : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (ρ mass normalization rate : ι → ℝ) (hρ : ∀ i, 0 < ρ i) {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (hVolume : Tendsto (fun i ↦ ρ i * (b i).volume) f atTop)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hMass : Tendsto mass f (𝓝 0)) (hMass₀ : ∀ᶠ i in f, 0 ≤ mass i)
    (hRate : Tendsto rate f (𝓝 0))
    (hNorm : Tendsto (fun i ↦ normalization i / (ρ i * (b i).volume)) f (𝓝 0))
    (hZ : ∀ᶠ i in f, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hFit : ∀ᶠ i in f, n + 1 ≤ (b i).particles)
    (hIdealTop : ∀ᶠ i in f, longProbe_idealMassivePartition (b i) (T i) (mass i) (n + 1) ≠ ∞)
    (hLog : ∀ᶠ i in f, Real.log (longProbe_idealMassivePartition (b i) (T i) (mass i) (n + 1)).toReal +
      mass i * (b i).particles - Real.log (interactionPartitionFunction (b i) (v i) (T i)) ≤ normalization i)
    (hUpper : ∀ᶠ i in f, interactionPartitionFunction ((b i).withParticles ((b i).particles - (n + 1))) (v i) (T i) /
        interactionPartitionFunction (b i) (v i) (T i) ≤ Real.exp (rate i * (n + 1 : ℕ))) :
    Tendsto (fun i ↦ interactionPartitionFunction ((b i).withParticles ((b i).particles - (n + 1))) (v i) (T i) /
      interactionPartitionFunction (b i) (v i) (T i)) f (𝓝 1) := by
  let c := idealCycleCoefficient β n / ((n + 1 : ℕ) : ℝ) / 2
  have hc' : 0 < idealCycleCoefficient β n / ((n + 1 : ℕ) : ℝ) :=
    div_pos (idealCycleCoefficient_pos hβ _) (by positivity)
  have hc : 0 < c := half_pos hc'
  have hMean := (tendsto_order.1 (tendsto_idealFixedCyclePoissonMean_div_densityVolume b T ρ mass
    hρ hβ hTemp hSideHeat hMass n)).1 c (half_lt_self hc')
  apply tendsto_canonicalFixedCyclePartitionRatio_of_idealCyclePoisson b v T n (fun i ↦ ρ i * (b i).volume)
    mass normalization (fun i ↦ rate i * (n + 1 : ℕ)) hVolume hMass hMass₀ _ hNorm hc _ hZ hFit hIdealTop hLog hUpper
  · simpa only [zero_mul] using hRate.mul_const ((n + 1 : ℕ) : ℝ)
  · exact hMean.mono fun i hi ↦ ((lt_div_iff₀ (mul_pos (hρ i) (b i).volume_pos)).mp hi).le

/-- A supported chemical potential at the full sector gives the rate
on the entire removal window, including removal of two short cycles. -/
theorem canonicalTerminalPartitionRatios_of_support (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {μ : ℝ} (P : ℕ)
    (hSupport : ∀ k ≤ min b.particles (2 * P), canonicalFreeEnergy b v T - μ * k ≤
      canonicalFreeEnergy (b.withParticles (b.particles - k)) v T) :
    ∀ k ≤ min b.particles (2 * P), interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
      interactionPartitionFunction b v T ≤ Real.exp ((T.val⁻¹ * μ) * k) := by
  intro k hk
  have hB : b.withParticles b.particles = b := by cases b; rfl
  have h := canonical_partitionRatio_le_of_support b v T (j := b.particles) (k := k) (μ := μ)
    (hB ▸ hZ) (interactionPartitionFunction_nonneg _ v T) (hB ▸ hSupport k hk)
  simpa only [hB] using h

/-- A small adjacent-free-energy window gives both the fixed-length
ratio limit and the two-cycle removal bound without further inputs
about the ideal count law. -/
theorem canonicalTerminalPartitionRatio_bounds_of_adjacent (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {k : ℕ} (hk : k ≤ b.particles)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) v T)
    (a : ℝ) (hAdjacent : ∀ j, b.particles - k ≤ j → j < b.particles →
      |adjacentDifference (fun m ↦ canonicalFreeEnergy (b.withParticles m) v T) j| ≤ a) :
    let ratio := interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
      interactionPartitionFunction b v T
    Real.exp (-(T.val⁻¹ * a * k)) ≤ ratio ∧ ratio ≤ Real.exp (T.val⁻¹ * a * k) := by
  have hB : b.withParticles b.particles = b := by cases b; rfl
  have h := canonical_partitionRatio_bounds_of_adjacentFreeEnergy b v T hk hBath (hB ▸ hZ)
    (fun j hj htop ↦ abs_le.mp (hAdjacent j hj htop))
  change Real.exp (T.val⁻¹ * (k : ℝ) * (-a)) ≤ _ ∧ _ ≤ Real.exp (T.val⁻¹ * (k : ℝ) * a) at h
  rw [hB] at h
  convert h using 3 <;> ring

theorem tendsto_canonicalFixedCyclePartitionRatio_of_adjacent
    {ι : Type*} {f : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (k : ℕ) (a : ι → ℝ)
    (hRate : Tendsto (fun i ↦ (T i).val⁻¹ * a i) f (𝓝 0))
    (hSupport : ∀ᶠ i in f, k ≤ (b i).particles ∧ 0 < interactionPartitionFunction (b i) (v i) (T i) ∧
      0 < interactionPartitionFunction ((b i).withParticles ((b i).particles - k)) (v i) (T i) ∧
      ∀ j, (b i).particles - k ≤ j → j < (b i).particles →
        |adjacentDifference (fun m ↦ canonicalFreeEnergy ((b i).withParticles m) (v i) (T i)) j| ≤ a i) :
    Tendsto (fun i ↦ interactionPartitionFunction ((b i).withParticles ((b i).particles - k)) (v i) (T i) /
      interactionPartitionFunction (b i) (v i) (T i)) f (𝓝 1) := by
  have h := hRate.mul_const (k : ℝ)
  rw [zero_mul] at h
  have hLo := Real.continuous_exp.continuousAt.tendsto.comp h.neg
  have hHi := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [neg_zero, Real.exp_zero] at hLo
  rw [Real.exp_zero] at hHi
  let ratio (i : ι) := interactionPartitionFunction ((b i).withParticles ((b i).particles - k)) (v i) (T i) /
    interactionPartitionFunction (b i) (v i) (T i)
  have hRatio : ∀ᶠ i in f,
      Real.exp (-((T i).val⁻¹ * a i * k)) ≤ ratio i ∧ ratio i ≤ Real.exp ((T i).val⁻¹ * a i * k) :=
    hSupport.mono fun i hi ↦ canonicalTerminalPartitionRatio_bounds_of_adjacent (b i) (v i) (T i)
      hi.2.1 hi.1 hi.2.2.1 (a i) hi.2.2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
    (hRatio.mono fun _ h ↦ h.1) (hRatio.mono fun _ h ↦ h.2)

end
end BoseEinstein
