import BoseEinstein.OpenCycleEndpointAverage

/-!
# Reduction to the below-critical endpoint estimate

The kernel is nonnegative, so a lower bound with an absolute error only
needs a proof where the ideal condensate fraction is bounded away from
zero. The box-density conversion preserves uniformity in temperature.
-/

namespace BoseEinstein

open Filter Set
open scoped ENNReal Topology

noncomputable section

/-- In the dilute limit the thermodynamic filter eventually contains only
boxes whose physical canonical partition function is positive at every
positive temperature. -/
theorem eventually_canonical_partition_pos (v : Interaction) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ b in thermodynamic ρ, ∀ T : Temperature,
      0 < interactionPartitionFunction b v T := by
  cases v with
  | bounded w =>
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun b T ↦
      boundedPartitionFunction_pos b w T
  | hardSphere a =>
    refine (eventually_admissibleHardSphereOccupationLaw a).mono fun ρ hρ ↦ ?_
    filter_upwards [hρ] with b hb
    obtain ⟨hb, _⟩ := hb
    let _ := hardSphereL2_nontrivial_of_domain_nonempty b hb
    intro T
    exact hardSpherePartitionFunction_pos b a T

/-- The physical endpoint estimate restricted to temperatures with ideal
condensate fraction at least a fixed positive constant. -/
def BelowCriticalOpenCycleEndpointLowerEstimate (v : Interaction) : Prop :=
  ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    ∀ T : Temperature, δ ≤ idealFraction ρ T →
      ∀ᶠ b in thermodynamic ρ,
        ENNReal.ofReal (ρ * (idealFraction ρ T - ε)) ≤ openCycleEndpointAverage b v T

theorem openCycleEndpointLowerEstimate_iff_belowCritical (v : Interaction) :
    OpenCycleEndpointLowerEstimate v ↔ BelowCriticalOpenCycleEndpointLowerEstimate v := by
  constructor
  · intro h δ _ ε hε
    exact (h ε hε).mono fun _ hρ T _ ↦ (hρ T).mono fun _ hb ↦ hb.2
  · intro h ε hε
    filter_upwards [h ε hε ε hε, eventually_canonical_partition_pos v,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ρ hρ hPos hρ₀
    intro T
    by_cases hs : ε ≤ idealFraction ρ T
    · filter_upwards [hρ T hs, hPos] with b hb hbPos
      exact ⟨hbPos T, hb⟩
    · refine hPos.mono fun b hb ↦ ⟨hb T, ?_⟩
      have hρ' : 0 < ρ := hρ₀
      have hError : ρ * (idealFraction ρ T - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hρ'.le (sub_nonpos.mpr (le_of_not_ge hs))
      rw [ENNReal.ofReal_eq_zero.mpr hError]
      exact zero_le

/-- To show the temperature-uniform bound, it suffices to prove the
sequential estimate at each limiting reduced temperature. A limit of zero
corresponds to the cold case and a positive limit to finite scaled inverse
temperature. -/
theorem belowCriticalOpenCycleEndpointLowerEstimate_of_sequences (v : Interaction)
    (hSeq : ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ (ρ : ℕ → ℝ) (T : ℕ → Temperature),
      (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝[>] 0) →
      (∀ n, δ ≤ idealFraction (ρ n) (T n)) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        Tendsto (fun n ↦ (T n).val / idealTemperature (ρ n)) atTop (𝓝 θ) →
        ∀ᶠ n in atTop, ∀ᶠ b in thermodynamic (ρ n),
          ENNReal.ofReal (ρ n * (idealFraction (ρ n) (T n) - ε)) ≤ openCycleEndpointAverage b v (T n)) :
    BelowCriticalOpenCycleEndpointLowerEstimate v := by
  classical
  intro δ hδ ε hε
  let P (ρ : ℝ) (T : Temperature) := ∀ᶠ b in thermodynamic ρ,
    ENNReal.ofReal (ρ * (idealFraction ρ T - ε)) ≤ openCycleEndpointAverage b v T
  change ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T, δ ≤ idealFraction ρ T → P ρ T
  by_contra h
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hbad : ∃ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ∃ T, δ ≤ idealFraction ρ T ∧ ¬ P ρ T := by
    apply ((not_eventually.1 h).and_eventually hpos).mono
    rintro ρ ⟨hn, hp⟩
    obtain ⟨T, hT⟩ := not_forall.mp hn
    exact ⟨hp, T, not_imp.mp hT⟩
  obtain ⟨ρ, hρ₀, hρ⟩ := exists_seq_forall_of_frequently hbad
  choose T hFrac hFail using fun n ↦ (hρ n).2
  let ratio (n : ℕ) := (T n).val / idealTemperature (ρ n)
  have hRatio (n : ℕ) : ratio n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (T n).property.le (idealTemperature_pos (hρ n).1).le, ?_⟩
    by_contra! hn
    have hPow := Real.one_le_rpow hn.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hF := hFrac n
    change δ ≤ max (1 - ratio n ^ (3 / 2 : ℝ)) 0 at hF
    rw [max_eq_right (sub_nonpos.mpr hPow)] at hF
    exact (not_le_of_gt hδ) hF
  obtain ⟨θ, hθ, ψ, hψ, hlim⟩ := isCompact_Icc.isSeqCompact (x := ratio) hRatio
  have hGood := hSeq δ hδ ε hε (ρ ∘ ψ) (T ∘ ψ) (fun n ↦ (hρ (ψ n)).1)
    (hρ₀.comp hψ.tendsto_atTop) (fun n ↦ hFrac (ψ n)) θ hθ hlim
  obtain ⟨n, hn⟩ := hGood.exists
  exact hFail (ψ n) hn

/-- The zero-mode fraction estimate also implies the physical endpoint
estimate after converting to density. -/
theorem openCycleEndpointLowerEstimate_of_zeroModeLowerEstimate (v : Interaction)
    (h : ZeroModeLowerEstimate (canonicalOccupationLaw v)) : OpenCycleEndpointLowerEstimate v := by
  intro ε hε
  have hHalf : 0 < ε / 2 := half_pos hε
  filter_upwards [h (ε / 2) hHalf, eventually_canonical_partition_pos v,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ρ hρ hPos hρ₀
  intro T
  have hρ' : 0 < ρ := hρ₀
  have hGap : ρ * (1 - ε / 2) < ρ := by nlinarith [mul_pos hρ' hHalf]
  have hD := (tendsto_order.1 (tendsto_density_thermodynamic ρ)).1 _ hGap
  filter_upwards [hρ T, hPos, hD, eventually_particles_pos hρ'] with b hLower hbPos hbD hN
  refine ⟨hbPos T, ?_⟩
  rw [← ofReal_canonicalCondensateDensity_eq_openCycleEndpointAverage b v T (hbPos T) ⟨0, hN⟩]
  apply ENNReal.ofReal_le_ofReal
  let u := meanFraction (canonicalOccupationLaw v) b T 0
  have hu : 0 ≤ u := meanFraction_nonneg _ _ _ _
  have hu₁ : u ≤ 1 := meanFraction_le_one _ _ _ _
  change idealFraction ρ T ≤ u + ε / 2 at hLower
  change ρ * (idealFraction ρ T - ε) ≤ b.density * u
  have hDiff : ρ - b.density ≤ ρ * (ε / 2) := by nlinarith only [hbD]
  have hProduct := (mul_le_mul_of_nonneg_right hDiff hu).trans
    (mul_le_of_le_one_right (mul_nonneg hρ'.le hHalf.le) hu₁)
  have hMean := mul_le_mul_of_nonneg_left hLower hρ'.le
  nlinarith only [hProduct, hMean]

/-- For both models, the remaining endpoint estimate below the ideal
temperature is equivalent to the manuscript's main theorem. -/
theorem standaloneTheorem1_iff_belowCriticalEndpoint :
    StandaloneTheorem1 ↔ ∀ v : Interaction, BelowCriticalOpenCycleEndpointLowerEstimate v := by
  constructor
  · intro h v
    exact (openCycleEndpointLowerEstimate_iff_belowCritical v).1
      (openCycleEndpointLowerEstimate_of_zeroModeLowerEstimate v
        (standaloneTheorem1_iff_zeroModeLowerEstimate.1 h v))
  · intro h
    exact standaloneTheorem1_of_openCycleEndpointLowerEstimate fun v ↦
      (openCycleEndpointLowerEstimate_iff_belowCritical v).2 (h v)

end
end BoseEinstein
