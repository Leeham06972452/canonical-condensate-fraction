import BoseEinstein.SparseProbeColdQuarterAnchorBath

/-! Escape of the actual centered cold prefix, uniformly in the chart pins. -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

open private measurableSet_sparseProbeBathEscapes from BoseEinstein.SparseProbeWarmBathPrefixEscape

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option backward.isDefEq.respectTransparency false in
theorem measurable_sparseProbeColdQuarterCenteredPrefix_noise (b : Box) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (side : Fin 2) (x : Torus b.side) (cutoff : Time) :
    Measurable (fun β ↦ configurationPrefix 1 b.side cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e side x β)) := by
  have hArg : Measurable (fun β : Bridge.Noise ↦ (e, x, β)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h := (measurable_sparseProbeColdQuarterCenteredPath b t τ σ root side).comp hArg
  exact (configurationPrefix_continuous 1 b.side cutoff).measurable.comp h

set_option maxHeartbeats 1600000 in
/-- A short prefix of the actual direct centered cold proposal leaves its
recorded anchor with probability at most cubic in its diffusive scale. -/
theorem exists_sparseProbeColdQuarterPrefixEscape_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Box) {t : ℝ}, 0 < t →
      ∀ (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
        (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (x : Torus b.side)
        (origin : Point) {H radius : ℝ}, 6 * H < b.side.val → 3 * H ≤ t → 0 < radius →
      (∀ j, dist (localTorusPositionProject b.side origin j)
        (staticProbeRootAnchor b τ σ root e.1.1 d j) ≤ 3 * H / 2) →
      (∀ j, dist (localTorusPositionProject b.side origin j) (x j) ≤ 3 * H / 2) →
      ∀ (cutoff : Time), t * (cutoff : ℝ) ≤ 1 →
      (∫⁻ β, (if ∃ u : Time, radius < torusDistance b.side (staticProbeRootAnchor b τ σ root e.1.1 d)
        (configurationPrefix 1 b.side cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e d x β) u 0)
        then 1 else 0 : ℝ≥0∞) ∂Bridge.law) ≤
        ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / radius) ^ 3) := by
  obtain ⟨C, hC, hMove⟩ := exists_sparseProbeInitialProposalMove_le_of_prefixDrift
  refine ⟨C, hC, ?_⟩
  intro b t ht τ σ root e d x origin H radius hSide hSpeed hRadius hAnchor hx cutoff hShort
  let y := staticProbeRootAnchor b τ σ root e.1.1 d
  let u := sparseProbeCoarseLift b.side origin y
  let v := sparseProbeCoarseLift b.side origin x
  let G := Real.sqrt (t / 2)
  have hG : G * Real.sqrt (2 * t) = t := by
    unfold G
    rw [← Real.sqrt_mul (by positivity), show t / 2 * (2 * t) = t ^ 2 by ring, Real.sqrt_sq ht.le]
  have hPins (j : Fin 3) : |v j - u j| ≤ G * Real.sqrt (2 * t) := by
    rw [hG]
    have hu : |u j - origin j| ≤ 3 * H / 2 := by
      rw [sparseProbeCoarseLift_sub_abs_eq_coordinateDist]
      exact hAnchor j
    have hv : |v j - origin j| ≤ 3 * H / 2 := by
      rw [sparseProbeCoarseLift_sub_abs_eq_coordinateDist]
      exact hx j
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
    obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith only [hu₂, hv₁, hSpeed], by linarith only [hu₁, hv₂, hSpeed]⟩
  have hDrift : G * Real.sqrt (cutoff : ℝ) ≤ 1 := by
    unfold G
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith only [hShort]
  let path (β : Bridge.Noise) := configurationPrefix 1 b.side cutoff
    (openArmPinnedSamplePath b.side t (u, v, β))
  let A := {p : ConfigurationPath 1 b.side | ∃ s : Time, radius < torusDistance b.side y (p s 0)}
  have hA : MeasurableSet A := measurableSet_sparseProbeBathEscapes b.side y radius
  have hPath : Measurable path := (configurationPrefix_continuous 1 b.side cutoff).measurable.comp
    ((measurable_openArmPinnedSamplePath b.side t).comp
      (show Measurable (fun β : Bridge.Noise ↦ (u, v, β)) from
        measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  let E := sparseProbeInitialProposalMove b.side t u v cutoff radius
  have hE : E = path ⁻¹' A := by
    have hProject : localTorusPositionProject b.side u = y := sparseProbeCoarseLift_project b.side origin y
    ext β
    change (∃ s, radius < torusDistance b.side (localTorusPositionProject b.side u)
      (openArmPinnedSamplePath b.side t (u, v, β) (prefixTime cutoff s) 0)) ↔ β ∈ path ⁻¹' A
    rw [hProject]
    rfl
  have hMeas : MeasurableSet E := hE ▸ hPath hA
  have hTest (β : Bridge.Noise) :
      (if ∃ s : Time, radius < torusDistance b.side y
        (configurationPrefix 1 b.side cutoff (sparseProbeColdQuarterCenteredPath b t τ σ root e d x β) s 0)
        then 1 else 0 : ℝ≥0∞) = E.indicator (fun _ ↦ 1) β := by
    rw [sparseProbeColdQuarterCenteredPath_chart b t τ σ root e d x β origin hSide hAnchor hx]
    by_cases h : β ∈ E
    · have h' : β ∈ path ⁻¹' A := hE ▸ h
      have hHit : ∃ s : Time, radius < torusDistance b.side y (path β s 0) := h'
      rw [indicator_of_mem h, ite_eq_left hHit]
    · have h' : β ∉ path ⁻¹' A := hE ▸ h
      have hHit : ¬ ∃ s : Time, radius < torusDistance b.side y (path β s 0) := h'
      rw [indicator_of_notMem h, ite_eq_right hHit]
  refine (lintegral_congr hTest).le.trans ?_
  change (∫⁻ β, E.indicator (1 : Bridge.Noise → ℝ≥0∞) β ∂Bridge.law) ≤ _
  rw [lintegral_indicator_one hMeas]
  exact hMove b.side ht u v (Real.sqrt_nonneg _) hPins cutoff hDrift hRadius

end
end BoseEinstein
