import BoseEinstein.IdealAnnulusInteractingPressure
import BoseEinstein.NormalPhasePhysicalRatios

/-!
# The temperature-uniform low-momentum upper estimate

A bad density and temperature sequence has a subsequence on which
the scaled inverse temperature converges in the extended half-line.
The normal phase, finite critical and condensed regimes, and cold
limit each give the required upper-tail estimate on that subsequence.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem integrable_unit_bounded_occupation {N : ℕ} (P : ProbabilityMeasure (Occupation N))
    {f : Occupation N → ℝ} (h₀ : ∀ n, 0 ≤ f n) (h₁ : ∀ n, f n ≤ 1) :
    Integrable f (P : Measure (Occupation N)) := by
  refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
  exact Eventually.of_forall fun n ↦ by
    rw [Real.norm_of_nonneg (h₀ n)]
    exact h₁ n

private theorem meanUpperTail_le_of_meanSquareError_le_sq (law : OccupationLaw) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (b : Box) (T : Temperature) (κ : ℝ) {η : ℝ} (hη : 0 < η)
    (hE : meanSquareError law ρ b T κ ≤ η ^ 2) :
    meanUpperTail law ρ b T κ ≤ η := by
  let P : ProbabilityMeasure (Occupation b.particles) := law b T
  let c := idealFraction ρ T
  let x (n : Occupation b.particles) := n.fraction b.side κ - c
  let s (n : Occupation b.particles) := max (x n) 0
  let E (n : Occupation b.particles) := n.cutoffError b.side κ c
  have hs : Integrable s (P : Measure (Occupation b.particles)) :=
    integrable_unit_bounded_occupation P (fun _ ↦ le_max_right _ _) fun n ↦ max_le
      ((sub_le_self _ (idealFraction_nonneg ρ T)).trans (n.fraction_le_one _ _)) zero_le_one
  have hI : Integrable E (P : Measure (Occupation b.particles)) :=
    integrable_unit_bounded_occupation P (fun n ↦ n.cutoffError_nonneg _ _ _) fun n ↦
      n.cutoffError_le_one _ _ (idealFraction_nonneg ρ T) (idealFraction_le_one hρ T)
  have hPoint (n : Occupation b.particles) : s n ^ 2 ≤ E n := by
    by_cases hx : 0 ≤ x n
    · rw [show s n = x n from max_eq_left hx]
      exact le_max_right _ _
    · rw [show s n = 0 from max_eq_right (le_of_not_ge hx), zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact n.cutoffError_nonneg _ _ _
  have h := integral_mono (hs.const_mul (2 * η)) ((integrable_const (η ^ 2)).add hI) (fun n ↦
    show (2 * η) * s n ≤ η ^ 2 + E n by nlinarith only [sq_nonneg (s n - η), hPoint n])
  rw [integral_const_mul] at h
  change (2 * η) * (∫ n, s n ∂(P : Measure (Occupation b.particles))) ≤
    ∫ n, η ^ 2 + E n ∂(P : Measure (Occupation b.particles)) at h
  rw [integral_add (integrable_const _) hI, integral_const, probReal_univ, one_smul] at h
  change (2 * η) * meanUpperTail law ρ b T κ ≤ η ^ 2 + meanSquareError law ρ b T κ at h
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * η by positivity)).1
  nlinarith only [h, hE]

private theorem exists_cutoff_of_cutoffLimitError_eq_zero (law : OccupationLaw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (T : Temperature) (h : cutoffLimitError law ρ T = 0) {η : ℝ} (hη : 0 < η) :
    ∃ κ : PositiveCutoff, ∀ᶠ b in thermodynamic ρ, meanUpperTail law ρ b T κ.val ≤ η := by
  have hlt : cutoffLimitError law ρ T < η ^ 2 := h.symm ▸ sq_pos_of_pos hη
  obtain ⟨κ, hκ⟩ : ∃ κ : PositiveCutoff, thermodynamicError law ρ T κ.val < η ^ 2 :=
    exists_lt_of_ciInf_lt hlt
  refine ⟨κ, (eventually_lt_of_limsup_lt hκ (isBoundedUnder_of ⟨1, fun b ↦
    meanSquareError_le_one law hρ b T κ.val⟩)).mono fun b hb ↦ ?_⟩
  exact meanUpperTail_le_of_meanSquareError_le_sq law hρ b T κ.val hη hb.le

private theorem meanUpperTail_le_idealDensity (law : OccupationLaw)
    {ρ : ℝ} (hρ : 0 < ρ) (b : Box) (T : Temperature) (κ : ℝ) :
    meanUpperTail law ρ b T κ ≤ zetaThreeHalves * scaledInverseTemperature ρ T ^ (-(3 / 2 : ℝ)) := by
  let c := idealFraction ρ T
  let B := zetaThreeHalves * scaledInverseTemperature ρ T ^ (-(3 / 2 : ℝ))
  let f (n : Occupation b.particles) := max (n.fraction b.side κ - c) 0
  have hI : Integrable f (law b T : Measure (Occupation b.particles)) :=
    integrable_unit_bounded_occupation (law b T) (fun _ ↦ le_max_right _ _) fun n ↦ max_le
      ((sub_le_self _ (idealFraction_nonneg ρ T)).trans (n.fraction_le_one _ _)) zero_le_one
  have hB : 0 ≤ B := mul_nonneg zetaThreeHalves_pos.le
    (Real.rpow_nonneg (scaledInverseTemperature_pos hρ T).le _)
  have hC : 1 - B ≤ c := by
    dsimp only [B, c, idealFraction]
    rw [scaledIdealDensity_eq hρ T]
    exact le_max_left _ _
  have h := integral_mono hI (integrable_const B) (fun n ↦
    show f n ≤ B from max_le (by linarith only [n.fraction_le_one b.side κ, hC]) hB)
  simpa only [meanUpperTail, integral_const, probReal_univ, one_smul] using h

private theorem eventually_above_ideal_of_scaledIdealDensity_gt {ι : Type*} {l : Filter ι}
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature) {A : ℝ} (hA : 1 < A)
    (h : ∀ᶠ i in l, A ≤ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) :
    ∃ δ > (0 : ℝ), ∀ᶠ i in l, (1 + δ) * idealTemperature (ρ i) ≤ (T i).val := by
  have hs : Tendsto (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      ((Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds)
  have hgt : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs₀, hsA⟩ := (hgt.and ((tendsto_order.1 hs).2 A hA)).exists
  refine ⟨s - 1, sub_pos.2 hs₀, ?_⟩
  filter_upwards [h] with i hi
  have hid := idealTemperature_pos (hρ i)
  rw [scaledIdealDensity_eq (hρ i) (T i)] at hi
  have hratio := (Real.rpow_le_rpow_iff (zero_le_one.trans hs₀.le)
    (div_nonneg (T i).property.le hid.le) (show 0 < (3 / 2 : ℝ) by norm_num)).1 (hsA.le.trans hi)
  rw [add_sub_cancel]
  exact (le_div_iff₀ hid).1 hratio

private theorem eventually_canonicalTail_above_ideal {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝[>] 0))
    (T : ι → Temperature) {A : ℝ} (hA : 1 < A)
    (h : ∀ᶠ i in l, A ≤ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ κ : PositiveCutoff, ∀ᶠ b in thermodynamic (ρ i),
      meanUpperTail (canonicalOccupationLaw v) (ρ i) b (T i) κ.val ≤ η := by
  obtain ⟨δ, hδ, hHot⟩ := eventually_above_ideal_of_scaledIdealDensity_gt ρ hρ T hA h
  filter_upwards [hHot, hρ₀.eventually (canonical_cutoffLimitError_eq_zero_above_ideal v hδ)] with i hi he
  exact exists_cutoff_of_cutoffLimitError_eq_zero _ (hρ i).le (T i) (he (T i) hi) hη

private theorem eventually_canonicalTail_of_inverseTemperatureLimit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝[>] 0)) (T : ι → Temperature)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ κ : PositiveCutoff, ∀ᶠ b in thermodynamic (ρ i),
      meanUpperTail (canonicalOccupationLaw v) (ρ i) b (T i) κ.val ≤ η := by
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  rcases hβ₀.eq_or_lt with h₀ | hpos
  · subst β₀
    have hβ' : Tendsto β l (𝓝[>] 0) := tendsto_inf.2 ⟨hβ, tendsto_principal.2
      (Eventually.of_forall fun i ↦ scaledInverseTemperature_pos (hρ i) (T i))⟩
    have hb : Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) l atTop :=
      (tendsto_const_mul_atTop_of_pos zetaThreeHalves_pos).2
        ((tendsto_rpow_neg_nhdsGT_zero (show -(3 / 2 : ℝ) < 0 by norm_num)).comp hβ')
    exact eventually_canonicalTail_above_ideal v ρ hρ hρ₀ T (by norm_num : (1 : ℝ) < 2) ((tendsto_atTop.1 hb) 2) hη
  · by_cases hCritical : zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) ≤ 1
    · exact lowMomentumUpperTail_of_finiteCondensedLimit v ρ hρ (hρ₀.mono_right nhdsWithin_le_nhds)
        T hpos hβ hCritical η hη
    · obtain ⟨A, hA, hA₀⟩ := exists_between (lt_of_not_ge hCritical)
      have hd : Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) l
          (𝓝 (zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)))) :=
        (((Real.continuousAt_rpow_const β₀ (-(3 / 2 : ℝ)) (Or.inl hpos.ne')).tendsto.comp hβ).const_mul _)
      exact eventually_canonicalTail_above_ideal v ρ hρ hρ₀ T hA
        (((tendsto_order.1 hd).1 A hA₀).mono fun _ hi ↦ hi.le) hη

private theorem eventually_canonicalTail_of_inverseTemperature_atTop {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ κ : PositiveCutoff, ∀ᶠ b in thermodynamic (ρ i),
      meanUpperTail (canonicalOccupationLaw v) (ρ i) b (T i) κ.val ≤ η := by
  have hd : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).comp hβ).const_mul zetaThreeHalves
  filter_upwards [(tendsto_order.1 hd).2 η hη] with i hi
  exact ⟨⟨1, zero_lt_one⟩, Eventually.of_forall fun b ↦
    (meanUpperTail_le_idealDensity (canonicalOccupationLaw v) (hρ i) b (T i) 1).trans hi.le⟩

/-- The canonical interacting occupation law satisfies the uniform
low-momentum upper-tail estimate of Section 12. -/
theorem canonical_lowMomentumUpperEstimate (v : Interaction) :
    LowMomentumUpperEstimate (canonicalOccupationLaw v) := by
  classical
  intro η hη
  let P (ρ : ℝ) (T : Temperature) := ∃ κ : PositiveCutoff,
    ∀ᶠ b in thermodynamic ρ, meanUpperTail (canonicalOccupationLaw v) ρ b T κ.val ≤ η
  change ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, P ρ T
  by_contra h
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hbad : ∃ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ¬∀ T, P ρ T :=
    ((not_eventually.1 h).and_eventually hpos).mono fun _ hρ ↦ hρ.symm
  obtain ⟨ρ, hρ₀, hρ⟩ := exists_seq_forall_of_frequently hbad
  choose T hbadT using fun n ↦ not_forall.1 ((hρ n).2)
  let β (n : ℕ) := scaledInverseTemperature (ρ n) (T n)
  obtain ⟨β₁, _, ψ, hψ, hlim⟩ :=
    (isCompact_univ : IsCompact (univ : Set ℝ≥0∞)).isSeqCompact
      (x := fun n ↦ ENNReal.ofReal (β n)) (fun _ ↦ mem_univ _)
  let σ := ρ ∘ ψ
  let S := T ∘ ψ
  have hσ : ∀ n, 0 < σ n := fun n ↦ (hρ (ψ n)).1
  have hσ₀ : Tendsto σ atTop (𝓝[>] 0) := hρ₀.comp hψ.tendsto_atTop
  let γ (n : ℕ) := scaledInverseTemperature (σ n) (S n)
  have hγ (n : ℕ) : 0 < γ n := scaledInverseTemperature_pos (hσ n) (S n)
  have hlim' : Tendsto (fun n ↦ ENNReal.ofReal (γ n)) atTop (𝓝 β₁) := hlim
  have hgood : ∀ᶠ n in atTop, P (σ n) (S n) := by
    by_cases htop : β₁ = ∞
    · have hγlim : Tendsto γ atTop atTop := by
        rw [htop] at hlim'
        apply tendsto_atTop.2
        intro a
        filter_upwards [(tendsto_order.1 hlim').1 (ENNReal.ofReal a) ENNReal.ofReal_lt_top] with n hn
        exact ((ENNReal.ofReal_lt_ofReal_iff (hγ n)).1 hn).le
      exact eventually_canonicalTail_of_inverseTemperature_atTop v σ hσ S hγlim hη
    · have hγlim : Tendsto γ atTop (𝓝 β₁.toReal) := by
        simpa only [Function.comp_def, ENNReal.toReal_ofReal (hγ _).le] using
          (ENNReal.continuousAt_toReal htop).tendsto.comp hlim'
      exact eventually_canonicalTail_of_inverseTemperatureLimit v σ hσ hσ₀ S ENNReal.toReal_nonneg hγlim hη
  obtain ⟨n, hn⟩ := hgood.exists
  exact hbadT (ψ n) hn

end
end BoseEinstein
