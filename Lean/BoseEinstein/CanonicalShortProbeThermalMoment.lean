import BoseEinstein.CanonicalShortProbeFreeCycleFactorization

/-! The physical canonical short-cycle moment from the weighted one-cycle comparison. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open private canonicalShortCycleSets_eq_full_of_matches from BoseEinstein.CanonicalShortProbeProfileMultiplicity

noncomputable section

/-- The normalized short-cycle moment only needs a one-cycle unrooted
activity for each permitted length and a per-particle removal ratio. -/
theorem mgf_canonicalShortCycleProbeCount_le_of_singleCycleActivity (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    (gain : ℝ≥0∞) (hGain : gain ≠ ∞)
    (hRatio : ∀ k ≤ b.particles,
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ gain ^ k)
    (A : ℕ → ℝ≥0∞) (hA : ∀ j : Fin Q, A (j.val + 1) ≠ ∞)
    (hSingle : ∀ d : ℕ, 0 < d → d ≤ Q → ∀ κ : Equiv.Perm (Fin d),
      canonicalShortCycleSets κ d = {Finset.univ} →
      (d : ℝ≥0∞)⁻¹ * (∫⁻ p, ENNReal.ofReal (Real.exp
        (field * canonicalCycleProbeCount (b.withParticles d) T D Finset.univ (κ, p)) - 1)
        ∂freePermutationLoopMeasure (b.withParticles d) (T.val⁻¹ / 2) κ) ≤ A d) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (∑ j : Fin Q, (gain ^ (j.val + 1) * A (j.val + 1)).toReal) := by
  apply mgf_canonicalShortCycleProbeCount_le_of_freeProfileActivity b v T hZ hD Q hfield gain hGain hRatio
    (fun j ↦ A (j.val + 1)) hA
  intro q k B hk
  have hSize : ∑ j : Fin Q, (j.val + 1) * (q j).val = B.particles := rfl
  apply canonicalShortProbeFreeProfileTest_sum_le_of_rooted_cycle_products B T D Q field
    (fun j ↦ (q j).val) hSize A
  intro κ hκ
  let A' (d : ℕ) : ℝ≥0∞ := if d ≤ Q then (d : ℝ≥0∞) * A d else ∞
  have hOne (d : ℕ) (hd : 0 < d) (σ : Equiv.Perm (Fin d))
      (hCycle : canonicalShortCycleSets σ d = {Finset.univ}) :
      (∫⁻ p, ENNReal.ofReal (Real.exp
        (field * canonicalCycleProbeCount (⟨d, b.side⟩ : Box) T D Finset.univ (σ, p)) - 1)
        ∂freePermutationLoopMeasure (⟨d, b.side⟩ : Box) (T.val⁻¹ / 2) σ) ≤ A' d := by
    by_cases hQ : d ≤ Q
    swap
    · simp only [A', ite_eq_right hQ, le_top]
    let I := ∫⁻ p, ENNReal.ofReal (Real.exp
      (field * canonicalCycleProbeCount (b.withParticles d) T D Finset.univ (σ, p)) - 1)
      ∂freePermutationLoopMeasure (b.withParticles d) (T.val⁻¹ / 2) σ
    change I ≤ A' d
    rw [show A' d = (d : ℝ≥0∞) * A d from ite_eq_left hQ]
    have h := mul_le_mul' (a := (d : ℝ≥0∞)) le_rfl (hSingle d hd hQ σ hCycle)
    change (d : ℝ≥0∞) * ((d : ℝ≥0∞)⁻¹ * I) ≤ _ at h
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _), one_mul] at h
  have hIntegral := lintegral_freeFullCycleProbeProduct_le_of_singleCycle b.side T hD field A' hOne k κ
  have hEq : ((canonicalFullCycleType κ).map A').prod =
      ((canonicalFullCycleType κ).map (fun d : ℕ ↦ (d : ℝ≥0∞) * A d)).prod := by
    congr 1
    apply Multiset.map_congr rfl
    intro d hd
    obtain ⟨j, hj⟩ := canonicalFullCycleType_mem_of_matches hSize hκ hd
    have hj₀ := j.isLt
    exact ite_eq_left (by omega)
  unfold canonicalShortProbeFreeProfileTest
  unfold canonicalShortProbeMatchesProfile at hκ
  simp only [ite_eq_left hκ]
  have hSets := canonicalShortCycleSets_eq_full_of_matches hSize hκ
  rw [hSets, ← hEq]
  exact hIntegral

/-- A sharp normalized thermal occupation upper bound from the physical
weighted root marginals of each openable free cycle. The gain in the
canonical partition ratio is the fugacity factor in the thermal sum. -/
theorem mgf_canonicalShortCycleProbeCount_le_of_weightedRootThermalBound (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field)
    {μ ε thermal : ℝ} (hε : 0 ≤ ε)
    (hRatio : ∀ k ≤ b.particles,
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
        ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k)))
    (hThermal : (∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
      (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ≤ thermal)
    (hRoot : ∀ d : ℕ, 0 < d → d ≤ Q → ∀ κ : Equiv.Perm (Fin d),
      canonicalShortCycleSets κ d = {Finset.univ} →
      let B := b.withParticles d
      ∀ (i : Fin d) (s : OAI.HardSphere.Wiener.Time) (side : Bool),
      (∫⁻ p, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (canonicalLoopHalfPath B T side (κ, p) s i) *
        ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount B T D Finset.univ (κ, p)))
        ∂freePermutationLoopMeasure B (T.val⁻¹ / 2) κ) ≤
        ENNReal.ofReal ((1 + ε) * (volume : Measure (Torus b.side)).real D) *
          freeTorusHeatKernel b.side (d * T.val⁻¹) 0 0) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (field * ((1 + ε) * (volume : Measure (Torus b.side)).real D) * thermal) := by
  let V := (1 + ε) * (volume : Measure (Torus b.side)).real D
  let gain := ENNReal.ofReal (Real.exp (T.val⁻¹ * μ))
  let H (d : ℕ) := freeTorusHeatKernel b.side (d * T.val⁻¹) 0 0
  let A (d : ℕ) := ENNReal.ofReal field * (ENNReal.ofReal V * H d)
  have hV : 0 ≤ V := mul_nonneg (by linarith) measureReal_nonneg
  have hH {d : ℕ} (hd : 0 < d) : H d ≠ ∞ :=
    freeTorusHeatKernel_ne_top b.side (mul_pos (Nat.cast_pos.mpr hd) (inv_pos.mpr T.property)) _ _
  have hGain (k : ℕ) : gain ^ k = ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (k : ℝ)]
  have hOne (d : ℕ) (hd : 0 < d) (hdQ : d ≤ Q) (κ : Equiv.Perm (Fin d))
      (hCycle : canonicalShortCycleSets κ d = {Finset.univ}) :=
    lintegral_canonicalCycleProbeExcess_unrooted_le (b.withParticles d) T hd hD hfield κ (ENNReal.ofReal V * H d)
      (fun i s ↦ hRoot d hd hdQ κ hCycle i s false) (fun i s ↦ hRoot d hd hdQ κ hCycle i s true)
  refine (mgf_canonicalShortCycleProbeCount_le_of_singleCycleActivity b v T hZ hD Q hfield gain ENNReal.ofReal_ne_top
    (fun k hk ↦ (hRatio k hk).trans_eq (hGain k).symm) A
    (fun j ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hH (Nat.succ_pos j.val))))
    hOne).trans (Real.exp_le_exp.mpr ?_)
  simp_rw [hGain, A, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal hfield, ENNReal.toReal_ofReal hV]
  have hExpand : (∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
      (field * (V * (H (j.val + 1)).toReal))) =
      field * V * (∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) * (H (j.val + 1)).toReal) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hExpand]
  exact mul_le_mul_of_nonneg_left hThermal (mul_nonneg hfield hV)

end
end BoseEinstein
