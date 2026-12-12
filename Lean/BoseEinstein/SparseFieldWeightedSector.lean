import BoseEinstein.SparseFieldPressureSectors
import BoseEinstein.SparseFieldPressureMarginal
import BoseEinstein.CanonicalShortProbePhysicalRoot
import BoseEinstein.FockSpectralComparison
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Max-normalized canonical sector weights

The canonical sector maximum normalizes the fugacity-weighted partition
functions. The excess uses the zero-field free energy and the field work in
the tilted sector. For a repulsive field its weighted value is bounded by
the unperturbed mean field work plus the sharp entropy term.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private canonicalLoopHalfPath_translate_at from BoseEinstein.CanonicalShortProbePhysicalRoot

noncomputable section

/-- The maximum perturbed sector ratio over particle numbers from zero to
the reference particle number. The field in the Hamiltonian is `-s f`. -/
def staticFieldMaxSectorRatio (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s μ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (b.particles + 1) ↦ staticFieldSectorRatio b v T f s μ j)

/-- A sector partition ratio divided by the maximal ratio. -/
def staticFieldSectorWeight (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s μ : ℝ) (j : Fin (b.particles + 1)) : ℝ :=
  staticFieldSectorRatio b v T f s μ j / staticFieldMaxSectorRatio b v T f s μ

/-- The normalized canonical path law for the field `-s f`. -/
def canonicalStaticFieldTiltedLaw (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) : Measure (CanonicalLoopSample b) :=
  staticFieldTiltedLaw (canonicalLoopMeasure b v T) (canonicalStaticFieldOccupation b T f) (s / T.val)

/-- The period-averaged occupation in the canonical law tilted by `-s f`. -/
def canonicalStaticFieldTiltedOccupation (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) : ℝ :=
  ∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalStaticFieldTiltedLaw b v T f s

/-- The canonical support-line cost plus the zero-field excess from tilting
the original law. The latter is the mean work minus the pressure. -/
def staticFieldSectorExcess (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s μ : ℝ) (j : Fin (b.particles + 1)) : ℝ :=
  canonicalFreeEnergy (b.withParticles j) v T - canonicalFreeEnergy b v T +
    μ * ((b.particles : ℝ) - j.val) +
    (s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s -
      canonicalStaticFieldPressure (b.withParticles j) v T f s)

section Weights

variable (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ}
  (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)

include hf hC in
theorem staticFieldSectorRatio_pos (s μ : ℝ) (j : ℕ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
    0 < staticFieldSectorRatio b v T f s μ j := by
  let B := b.withParticles j
  let ν := canonicalLoopMeasure B v T
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  have hR := staticFieldPartitionRatio_pos ν
    (measurable_canonicalStaticFieldOccupation B T hf)
    (abs_canonicalStaticFieldOccupation_le B T hC) (s / T.val)
  rw [staticFieldSectorRatio, canonicalStaticFieldLoopMeasure_univ B v T hf hC hZj,
    ENNReal.toReal_ofReal (mul_pos hZj hR).le]
  exact div_pos (mul_pos (Real.exp_pos _) (mul_pos hZj hR)) hZ

theorem staticFieldSectorRatio_eq_zero_of_partition_nonpos (f : Torus b.side → ℝ)
    (s μ : ℝ) (j : ℕ) (hZj : interactionPartitionFunction (b.withParticles j) v T ≤ 0) :
    staticFieldSectorRatio b v T f s μ j = 0 := by
  let B := b.withParticles j
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hMass : permutationLoopMeasure B v (T.val⁻¹ / 2) univ = 0 := by
    rw [permutationLoopMeasure_univ B v ht, ← interactionPartitionFunction_eq_symmetrizedCycleTrace,
      ENNReal.ofReal_eq_zero.mpr hZj]
  rw [staticFieldSectorRatio, canonicalStaticFieldLoopMeasure, Measure.measure_univ_eq_zero.mp hMass]
  simp

theorem interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos (s μ : ℝ) (j : ℕ)
    (hRatio : 0 < staticFieldSectorRatio b v T f s μ j) :
    0 < interactionPartitionFunction (b.withParticles j) v T := by
  by_contra! h
  rw [staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f s μ j h] at hRatio
  exact (lt_irrefl 0) hRatio

theorem staticFieldSectorRatio_le_max (f : Torus b.side → ℝ) (s μ : ℝ)
    (j : Fin (b.particles + 1)) :
    staticFieldSectorRatio b v T f s μ j ≤ staticFieldMaxSectorRatio b v T f s μ :=
  Finset.le_sup' (fun k : Fin (b.particles + 1) ↦ staticFieldSectorRatio b v T f s μ k)
    (Finset.mem_univ j)

theorem exists_staticFieldActiveSector (f : Torus b.side → ℝ) (s μ : ℝ) :
    ∃ j : Fin (b.particles + 1),
      staticFieldMaxSectorRatio b v T f s μ = staticFieldSectorRatio b v T f s μ j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun k : Fin (b.particles + 1) ↦ staticFieldSectorRatio b v T f s μ k)
  exact ⟨j, hj⟩

include hf hC

theorem staticFieldMaxSectorRatio_pos (s μ : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T) :
    0 < staticFieldMaxSectorRatio b v T f s μ :=
  (staticFieldSectorRatio_pos b v T hf hC s μ b.particles hZ hZ).trans_le
    (staticFieldSectorRatio_le_max b v T f s μ (Fin.last b.particles))

theorem staticFieldSectorWeight_pos_le_one (s μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
    0 < staticFieldSectorWeight b v T f s μ j ∧ staticFieldSectorWeight b v T f s μ j ≤ 1 := by
  have hQ := staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ
  exact ⟨div_pos (staticFieldSectorRatio_pos b v T hf hC s μ j hZ hZj) hQ,
    (div_le_one hQ).mpr (staticFieldSectorRatio_le_max b v T f s μ j)⟩

theorem staticFieldSectorWeight_nonneg_le_one (s μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T) :
    0 ≤ staticFieldSectorWeight b v T f s μ j ∧ staticFieldSectorWeight b v T f s μ j ≤ 1 := by
  rcases lt_or_ge 0 (interactionPartitionFunction (b.withParticles j) v T) with hZj | hZj
  · exact ⟨(staticFieldSectorWeight_pos_le_one b v T hf hC s μ j hZ hZj).1.le,
      (staticFieldSectorWeight_pos_le_one b v T hf hC s μ j hZ hZj).2⟩
  · simp [staticFieldSectorWeight, staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f s μ j hZj]

theorem staticFieldMaxSectorRatio_mul_weight (s μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T) :
    staticFieldMaxSectorRatio b v T f s μ * staticFieldSectorWeight b v T f s μ j =
      staticFieldSectorRatio b v T f s μ j := by
  rw [staticFieldSectorWeight, mul_div_cancel₀ _ (staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ).ne']

theorem staticFieldSectorWeight_eq_one_of_active (s μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T)
    (hActive : staticFieldMaxSectorRatio b v T f s μ = staticFieldSectorRatio b v T f s μ j) :
    staticFieldSectorWeight b v T f s μ j = 1 := by
  rw [staticFieldSectorWeight, ← hActive,
    div_self (staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ).ne']

/-- The exact logarithmic identity for the sector excess and the field work. -/
theorem staticFieldSectorExcess_eq_log (s μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
    staticFieldSectorExcess b v T f s μ j =
      -T.val * Real.log (staticFieldMaxSectorRatio b v T f s μ *
        staticFieldSectorWeight b v T f s μ j) +
      s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s := by
  rw [staticFieldMaxSectorRatio_mul_weight b v T hf hC s μ j hZ, neg_mul,
    staticFieldSectorRatio_log b v T hf hC s μ j hZ hZj]
  unfold staticFieldSectorExcess
  ring

theorem staticFieldSectorExcess_nonneg (s μ : ℝ) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T) :
    0 ≤ staticFieldSectorExcess b v T f s μ j := by
  have hWork := (canonicalStaticFieldPressure_bounds (b.withParticles j) v T hf hC hZj s).2
  unfold staticFieldSectorExcess canonicalStaticFieldTiltedOccupation canonicalStaticFieldTiltedLaw
  linarith

omit hf hC in
theorem canonicalStaticFieldOccupation_nonneg (hf₀ : ∀ x, 0 ≤ f x)
    (p : CanonicalLoopSample b) : 0 ≤ canonicalStaticFieldOccupation b T f p := by
  have hHalf (ω : ConfigurationPath b.particles b.side) : 0 ≤ staticFieldHalfOccupation b f ω :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf₀ _
  exact div_nonneg (add_nonneg (hHalf _) (hHalf _)) (by norm_num)

theorem staticFieldMaxSectorRatio_zero (μ : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ j : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T) :
    staticFieldMaxSectorRatio b v T f 0 μ = 1 := by
  have hP (j : Fin (b.particles + 1)) (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
      canonicalStaticFieldPressure (b.withParticles j) v T f 0 = 0 := by
    have h := canonicalStaticFieldPressure_bounds (b.withParticles j) v T hf hC hZj 0
    simp only [zero_mul] at h
    exact le_antisymm h.2 h.1
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    by_cases hZj : 0 < interactionPartitionFunction (b.withParticles j) v T
    swap
    · simp [staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f 0 μ j (le_of_not_gt hZj)]
    have h := staticFieldSectorRatio_log b v T hf hC 0 μ j hZ hZj
    have hLog : Real.log (staticFieldSectorRatio b v T f 0 μ j) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ T.property
      rw [h, hP j hZj]
      linarith [hSupport j]
    simpa only [Real.exp_zero] using (Real.log_le_iff_le_exp
      (staticFieldSectorRatio_pos b v T hf hC 0 μ j hZ hZj)).mp hLog
  · let j := Fin.last b.particles
    have h := staticFieldSectorRatio_log b v T hf hC 0 μ j hZ hZ
    have hLog : Real.log (staticFieldSectorRatio b v T f 0 μ j) = 0 := by
      apply (mul_left_cancel₀ T.property.ne')
      rw [h, hP j hZ]
      change 0 - (canonicalFreeEnergy b v T - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - b.particles)) = T.val * 0
      ring
    have hRatio : staticFieldSectorRatio b v T f 0 μ j = 1 := by
      rw [← Real.exp_log (staticFieldSectorRatio_pos b v T hf hC 0 μ j hZ hZ), hLog, Real.exp_zero]
    simpa only [hRatio] using staticFieldSectorRatio_le_max b v T f 0 μ j

/-- The reference sector and the lower tangent inequality bound the
negative logarithm of the maximum for either sign of the field. -/
theorem neg_log_staticFieldMaxSectorRatio_le_reference (s μ : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T) :
    -T.val * Real.log (staticFieldMaxSectorRatio b v T f s μ) ≤
      -s * (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) := by
  let n := Fin.last b.particles
  have hLower := Real.log_le_log (staticFieldSectorRatio_pos b v T hf hC s μ n hZ hZ)
    (staticFieldSectorRatio_le_max b v T f s μ n)
  apply (mul_le_mul_of_nonpos_left hLower (neg_nonpos.mpr T.property.le)).trans
  rw [neg_mul, staticFieldSectorRatio_log b v T hf hC s μ n hZ hZ]
  have h := (canonicalStaticFieldPressure_bounds b v T hf hC hZ s).1
  change -(canonicalStaticFieldPressure b v T f s -
    (canonicalFreeEnergy b v T - canonicalFreeEnergy b v T +
      μ * ((b.particles : ℝ) - b.particles))) ≤ _
  linarith

/-- For a repulsive field `a f`, the negated log maximum is bounded by
testing the reference sector in the original canonical law. -/
theorem staticFieldMaxSectorRatio_repulsive_log_bounds {a : ℝ} (ha : 0 ≤ a)
    (hf₀ : ∀ x, 0 ≤ f x) (μ : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ j : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T) :
    0 ≤ -T.val * Real.log (staticFieldMaxSectorRatio b v T f (-a) μ) ∧
      -T.val * Real.log (staticFieldMaxSectorRatio b v T f (-a) μ) ≤
        a * (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) := by
  obtain ⟨j, hj⟩ := exists_staticFieldActiveSector b v T f (-a) μ
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (-a) μ j
    (hj ▸ staticFieldMaxSectorRatio_pos b v T hf hC (-a) μ hZ)
  have hMean : 0 ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-a) :=
    integral_nonneg (canonicalStaticFieldOccupation_nonneg (b.withParticles j) T hf₀)
  have hWork := (canonicalStaticFieldPressure_bounds (b.withParticles j) v T hf hC
    hZj (-a)).2
  change _ ≤ -a * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-a) at hWork
  have hPressure := hWork.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hMean)
  constructor
  · rw [hj, neg_mul, staticFieldSectorRatio_log b v T hf hC (-a) μ j hZ hZj]
    linarith [hSupport j]
  · simpa only [neg_neg] using neg_log_staticFieldMaxSectorRatio_le_reference b v T hf hC (-a) μ hZ

theorem staticFieldMaxSectorRatio_repulsive_le_one {a : ℝ} (ha : 0 ≤ a)
    (hf₀ : ∀ x, 0 ≤ f x) (μ : ℝ) (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ j : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T) :
    staticFieldMaxSectorRatio b v T f (-a) μ ≤ 1 := by
  have h := (staticFieldMaxSectorRatio_repulsive_log_bounds b v T hf hC ha hf₀ μ hZ hSupport).1
  have hLog : Real.log (staticFieldMaxSectorRatio b v T f (-a) μ) ≤ 0 := by
    rw [neg_mul, neg_nonneg] at h
    exact nonpos_of_mul_nonpos_right (by simpa only [mul_comm] using h) T.property
  simpa only [Real.exp_zero] using
    (Real.log_le_iff_le_exp (staticFieldMaxSectorRatio_pos b v T hf hC (-a) μ hZ)).mp hLog

omit hf hC in
private theorem neg_mul_log_le_exp_neg_one {q : ℝ} (hq : 0 ≤ q) :
    -(q * Real.log q) ≤ Real.exp (-1) := by
  have hMin : Real.exp (-1) * Real.log (Real.exp (-1)) ≤ q * Real.log q := by
    rcases le_total q (Real.exp (-1)) with h | h
    · exact Real.mul_log_strictAntiOn.antitoneOn ⟨hq, h⟩ ⟨(Real.exp_pos _).le, le_rfl⟩ h
    · exact Real.mul_log_strictMonoOn.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  rw [Real.log_exp, mul_neg_one] at hMin
  linarith

/-- A repulsive field bounds the weighted excess in every sector by
unperturbed field work plus `T / e`. -/
theorem staticFieldSectorWeight_mul_excess_le {a : ℝ} (ha : 0 ≤ a)
    (hf₀ : ∀ x, 0 ≤ f x) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ k : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - k.val) ≤
        canonicalFreeEnergy (b.withParticles k) v T) :
    staticFieldSectorWeight b v T f (-a) μ j * staticFieldSectorExcess b v T f (-a) μ j ≤
      a * (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) +
        T.val * Real.exp (-1) := by
  let Q := staticFieldMaxSectorRatio b v T f (-a) μ
  let q := staticFieldSectorWeight b v T f (-a) μ j
  have hLog := staticFieldMaxSectorRatio_repulsive_log_bounds b v T hf hC ha hf₀ μ hZ hSupport
  by_cases hZj : 0 < interactionPartitionFunction (b.withParticles j) v T
  swap
  · rw [staticFieldSectorWeight,
      staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f (-a) μ j (le_of_not_gt hZj),
      zero_div, zero_mul]
    exact add_nonneg (hLog.1.trans hLog.2) (mul_nonneg T.property.le (Real.exp_pos _).le)
  have hQ : 0 < Q := staticFieldMaxSectorRatio_pos b v T hf hC (-a) μ hZ
  have hq : 0 < q ∧ q ≤ 1 := staticFieldSectorWeight_pos_le_one b v T hf hC (-a) μ j hZ hZj
  have hWork : 0 ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-a) :=
    integral_nonneg (canonicalStaticFieldOccupation_nonneg (b.withParticles j) T hf₀)
  rw [staticFieldSectorExcess_eq_log b v T hf hC (-a) μ j hZ hZj]
  change q * (-T.val * Real.log (Q * q) + -a * _) ≤ _
  rw [Real.log_mul hQ.ne' hq.1.ne', mul_add, mul_add]
  have hMax := (mul_le_of_le_one_left hLog.1 hq.2).trans hLog.2
  have hEnt := mul_le_mul_of_nonneg_left (neg_mul_log_le_exp_neg_one hq.1.le) T.property.le
  have hNeg := mul_nonpos_of_nonneg_of_nonpos hq.1.le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hWork)
  change q * (-T.val * Real.log Q) ≤ _ at hMax
  linarith

end Weights

section ReferenceOccupation

/-- At every phase a one-body coordinate of the unperturbed canonical law
has the normalized volume law. -/
theorem integral_canonicalLoopHalfPath_coordinate (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (side : Bool) (u : Time) (i : Fin b.particles) :
    (∫ p, f (canonicalLoopHalfPath b T side p u i) ∂canonicalLoopMeasure b v T) =
      b.volume⁻¹ * ∫ x, f x := by
  let μ := canonicalLoopMeasure b v T
  let X (p : CanonicalLoopSample b) := canonicalLoopHalfPath b T side p u i
  let η : Measure (Torus b.side) := volume
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  have hX : Measurable X := ((measurable_pi_apply i).comp (continuous_eval_const u).measurable).comp
    (measurable_canonicalLoopHalfPath b T side)
  let _ : (μ.map X).IsAddLeftInvariant := isAddLeftInvariant_map_of_equivariant μ X hX
    (translateCanonicalLoopSample b)
    (fun z ↦ (translateCanonicalLoopSample_preserving b v T z).measurable)
    (fun z ↦ (translateCanonicalLoopSample_preserving b v T z).map_eq)
    (fun z p ↦ (canonicalLoopHalfPath_translate_at b T p.1 p.2 z i u side).trans (add_comm _ _))
    (fun _ ↦ measurable_const.add measurable_id)
  have hMeasure := Measure.isAddInvariant_eq_smul_of_compactSpace (μ.map X) η
  have hVolume : η.real univ = b.volume := localState_torusVolumeReal b.side
  have hScale : ((μ.map X).addHaarScalarFactor η : ℝ) = b.volume⁻¹ := by
    have hMass := congrArg (fun ν : Measure (Torus b.side) ↦ ν.real univ) hMeasure
    change (μ.map X).real univ = (((μ.map X).addHaarScalarFactor η : ℝ≥0∞) • η).real univ at hMass
    rw [measureReal_def, Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ,
      ENNReal.toReal_one, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ← measureReal_def, hVolume] at hMass
    simpa only [one_div] using (eq_div_iff b.volume_pos.ne').mpr hMass.symm
  rw [← integral_map_of_stronglyMeasurable (μ := μ) hX hf.stronglyMeasurable, hMeasure]
  change (∫ x, f x ∂((μ.map X).addHaarScalarFactor η : ℝ≥0∞) • η) = _
  rw [integral_smul_measure, ENNReal.coe_toReal, hScale, smul_eq_mul]

/-- A common mean over both half paths and all phases equals the mean
period-averaged occupation. -/
theorem integral_canonicalStaticFieldOccupation_eq_of_phaseMean (b : Box) (T : Temperature)
    (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ]
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {m : ℝ} (hPhase : ∀ (side : Bool) (u : Time),
      (∫ p, ∑ i : Fin b.particles, f (canonicalLoopHalfPath b T side p u i) ∂μ) = m) :
    (∫ p, canonicalStaticFieldOccupation b T f p ∂μ) = m := by
  let F (side : Bool) (p : CanonicalLoopSample b) (u : Time) :=
    ∑ i : Fin b.particles, f (canonicalLoopHalfPath b T side p u i)
  let H (side : Bool) (p : CanonicalLoopSample b) :=
    staticFieldHalfOccupation b f (canonicalLoopHalfPath b T side p)
  have hF (side : Bool) : Measurable (Function.uncurry (F side)) := by
    have hEval : Continuous (fun q : ConfigurationPath b.particles b.side × Time ↦ q.1 q.2) := by
      fun_prop
    exact Finset.measurable_sum _ (fun i _ ↦ hf.comp ((measurable_pi_apply i).comp
      (hEval.measurable.comp (((measurable_canonicalLoopHalfPath b T side).comp measurable_fst).prodMk
        measurable_snd))))
  have hBound (side : Bool) (p : CanonicalLoopSample b) (u : Time) :
      ‖F side p u‖ ≤ b.particles * C := by
    calc
      _ ≤ ∑ i : Fin b.particles, ‖f (canonicalLoopHalfPath b T side p u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin b.particles, C := Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.norm_eq_abs] using hC (canonicalLoopHalfPath b T side p u i)
      _ = _ := by simp
  have hInt (side : Bool) : Integrable (Function.uncurry (F side)) (μ.prod volume) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (hF side).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun q ↦ hBound side q.1 q.2))
  have hIntH (side : Bool) : Integrable (H side) μ := (hInt side).integral_prod_left
  have hMean (side : Bool) : (∫ p, H side p ∂μ) = m := by
    change (∫ p, (∫ u : Time, F side p u) ∂μ) = _
    rw [integral_integral_swap (hInt side)]
    exact (integral_congr_ae (Filter.Eventually.of_forall (hPhase side))).trans
      (by simp only [integral_const, probReal_univ, one_smul])
  change (∫ p, (H false p + H true p) / 2 ∂μ) = _
  rw [integral_div, integral_add (hIntH false) (hIntH true), hMean false, hMean true]
  ring

/-- The mean field work in the unperturbed sector is exactly particle
density times the spatial integral of the field. -/
theorem integral_canonicalStaticFieldOccupation (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) =
      b.density * ∫ x, f x := by
  let μ := canonicalLoopMeasure b v T
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  apply integral_canonicalStaticFieldOccupation_eq_of_phaseMean b T μ hf hC
  intro side u
  have h_i (i : Fin b.particles) : Integrable
      (fun p ↦ f (canonicalLoopHalfPath b T side p u i)) μ := by
    have hMeas : Measurable (fun p ↦ f (canonicalLoopHalfPath b T side p u i)) :=
      hf.comp (((measurable_pi_apply i).comp (continuous_eval_const u).measurable).comp
        (measurable_canonicalLoopHalfPath b T side))
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hMeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hC _))
  rw [integral_finsetSum _ (fun i _ ↦ h_i i)]
  calc
    _ = ∑ _i : Fin b.particles, b.volume⁻¹ * ∫ x, f x :=
      Finset.sum_congr rfl fun i _ ↦ integral_canonicalLoopHalfPath_coordinate b v T hZ hf side u i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Box.density, div_eq_mul_inv, mul_assoc]

/-- The repulsive weighted excess bound in terms of the spatial mass of
the external field. -/
theorem staticFieldSectorWeight_mul_excess_le_density (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {a : ℝ} (ha : 0 ≤ a)
    (hf₀ : ∀ x, 0 ≤ f x) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ k : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - k.val) ≤
        canonicalFreeEnergy (b.withParticles k) v T) :
    staticFieldSectorWeight b v T f (-a) μ j * staticFieldSectorExcess b v T f (-a) μ j ≤
      a * (b.density * ∫ x, f x) + T.val * Real.exp (-1) := by
  rw [← integral_canonicalStaticFieldOccupation b v T hZ hf hC]
  exact staticFieldSectorWeight_mul_excess_le b v T hf hC ha hf₀ μ j hZ hSupport

end ReferenceOccupation

section TiltedCut

/-- The tilted law is the unnormalized loop measure divided by its mass. -/
theorem canonicalStaticFieldTiltedLaw_eq_normalize (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    canonicalStaticFieldTiltedLaw b v T f s =
      (canonicalStaticFieldLoopMeasure b v T f s univ)⁻¹ •
        canonicalStaticFieldLoopMeasure b v T f s := by
  let μ := canonicalLoopMeasure b v T
  let A := canonicalStaticFieldOccupation b T f
  let R := staticFieldPartitionRatio μ A (s / T.val)
  let W (p : CanonicalLoopSample b) := ENNReal.ofReal (Real.exp ((s / T.val) * A p))
  let P := permutationLoopMeasure b v (T.val⁻¹ / 2)
  let Z := interactionPartitionFunction b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hA := measurable_canonicalStaticFieldOccupation b T hf
  have hR : 0 < R := staticFieldPartitionRatio_pos μ hA
    (abs_canonicalStaticFieldOccupation_le b T hC) (s / T.val)
  have hW : Measurable W := ((hA.const_mul _).exp).ennreal_ofReal
  have hD : (fun p ↦ ENNReal.ofReal (Real.exp ((s / T.val) * A p) / R)) =
      (ENNReal.ofReal R)⁻¹ • W := by
    funext p
    change _ = (ENNReal.ofReal R)⁻¹ * ENNReal.ofReal (Real.exp ((s / T.val) * A p))
    rw [← ENNReal.ofReal_inv_of_pos hR,
      ← ENNReal.ofReal_mul (inv_pos.mpr hR).le, div_eq_inv_mul]
  change μ.withDensity _ = _ • P.withDensity W
  rw [hD, withDensity_smul _ hW, canonicalStaticFieldLoopMeasure_univ b v T hf hC hZ]
  change _ • (((ENNReal.ofReal Z)⁻¹ • P).withDensity W) =
    (ENNReal.ofReal (Z * R))⁻¹ • P.withDensity W
  rw [withDensity_smul_measure, smul_smul, ENNReal.ofReal_mul hZ.le,
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
    mul_comm (ENNReal.ofReal R)⁻¹]

/-- The one-body test at the common cut has the physical two-kernel
formula and exact canonical normalization in the tilted sector. -/
theorem lintegral_canonicalStaticFieldTiltedLaw_cut_oneBody (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (s : ℝ) {g : Torus b.side → ℝ≥0∞} (hg : Measurable g) :
    let t := T.val⁻¹ / 2
    let a := s / T.val / 2
    (∫⁻ p, ∑ i : Fin b.particles, g (p.2.1.1 i) ∂canonicalStaticFieldTiltedLaw b v T f s) =
      (canonicalStaticFieldLoopMeasure b v T f s univ)⁻¹ *
        (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
            (∑ i : Fin b.particles, g (e.1 i)) * staticFieldEndpointKernel b v t f a e *
              staticFieldEndpointKernel b v t f a (e.1, relabelConfiguration b σ e.2)
            ∂EndpointVolume b) := by
  intro t a
  let G (e : LabelledEndpoints b) := ∑ i : Fin b.particles, g (e.1 i)
  have hG : Measurable G := Finset.measurable_sum _ (fun i _ ↦
    hg.comp ((measurable_pi_apply i).comp measurable_fst))
  rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hC hZ, lintegral_smul_measure, smul_eq_mul]
  exact congrArg (_ * ·) (lintegral_canonicalStaticFieldLoopMeasure_cut b v T hf s hG)

/-- The mean of a one-body test at the common cut in the tilted law. -/
def canonicalStaticFieldCutOccupation (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) : ℝ :=
  ∫ p, ∑ i : Fin b.particles, f (p.2.1.1 i) ∂canonicalStaticFieldTiltedLaw b v T f s

/-- Time-translation invariance of the tilted one-body test identifies
the mean at the common cut with the period-averaged occupation. -/
theorem canonicalStaticFieldTiltedOccupation_eq_cut_of_phaseMean (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    (s : ℝ) (hPhase : ∀ (side : Bool) (u : Time),
      (∫ p, ∑ i : Fin b.particles, f (canonicalLoopHalfPath b T side p u i)
        ∂canonicalStaticFieldTiltedLaw b v T f s) = canonicalStaticFieldCutOccupation b v T f s) :
    canonicalStaticFieldTiltedOccupation b v T f s = canonicalStaticFieldCutOccupation b v T f s := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure (canonicalStaticFieldTiltedLaw b v T f s) :=
    isProbabilityMeasure_staticFieldTiltedLaw _ (measurable_canonicalStaticFieldOccupation b T hf)
      (abs_canonicalStaticFieldOccupation_le b T hC) (s / T.val)
  exact integral_canonicalStaticFieldOccupation_eq_of_phaseMean b T _ hf hC hPhase

end TiltedCut

/-- Given the static-field Gibbs free-energy identity and the matching mean
field work, the path-sector excess is the excess of the spectral trial. -/
theorem staticFieldSectorExcess_eq_spectralTrial (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (s μ : ℝ) (j : Fin (b.particles + 1)) (trial : SectorSpectralTrial (b.withParticles j) v)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hOccupation : canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s =
      canonicalStaticFieldCutOccupation (b.withParticles j) v T f s)
    (hGibbs : trial.energy - T.val * trial.entropy -
      s * canonicalStaticFieldCutOccupation (b.withParticles j) v T f s =
        -T.val * Real.log (canonicalStaticFieldLoopMeasure (b.withParticles j) v T f s univ).toReal) :
    staticFieldSectorExcess b v T f s μ j =
      trial.energy - T.val * trial.entropy - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - j.val) := by
  let B := b.withParticles j
  let Z := interactionPartitionFunction B v T
  let ν := canonicalLoopMeasure B v T
  let A := canonicalStaticFieldOccupation B T f
  let R := staticFieldPartitionRatio ν A (s / T.val)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  have hR : 0 < R := staticFieldPartitionRatio_pos ν (measurable_canonicalStaticFieldOccupation B T hf)
    (abs_canonicalStaticFieldOccupation_le B T hC) (s / T.val)
  rw [canonicalStaticFieldLoopMeasure_univ B v T hf hC hZj,
    ENNReal.toReal_ofReal (mul_pos hZj hR).le, Real.log_mul hZj.ne' hR.ne'] at hGibbs
  change _ = -T.val * (Real.log Z + Real.log R) at hGibbs
  unfold staticFieldSectorExcess
  rw [hOccupation]
  change -T.val * Real.log Z - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) +
    (s * canonicalStaticFieldCutOccupation B v T f s - T.val * Real.log R) = _
  linarith

end
end BoseEinstein
