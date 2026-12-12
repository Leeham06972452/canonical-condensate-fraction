import BoseEinstein.Transition

/-!
# Critical temperatures

Corollary 2 defines two thresholds using the lower and upper thermodynamic
condensate densities. Their common dilute limit follows from the bounds on
either side of the ideal temperature.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

theorem lowerCondensateDensity_le_upperCondensateDensity (law : OccupationLaw)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Temperature) :
    lowerCondensateDensity law ρ T ≤ upperCondensateDensity law ρ T := by
  let := thermodynamic_neBot hρ
  have hρ' : ∀ᶠ b in thermodynamic ρ, b.density < ρ + 1 :=
    (tendsto_order.1 (tendsto_density_thermodynamic ρ)).2 _ (by linarith)
  have hupper : ∀ᶠ b in thermodynamic ρ, condensateDensity law b T ≤ ρ + 1 :=
    hρ'.mono (fun b hb ↦ (condensateDensity_le_density law b T).trans hb.le)
  exact liminf_le_limsup (isBoundedUnder_of_eventually_le hupper)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun b ↦ condensateDensity_nonneg law b T)))

/-- The supremum of temperatures below which the lower density stays positive. -/
def lowerCriticalTemperature (law : OccupationLaw) (ρ : ℝ) : ℝ :=
  sSup {t : ℝ | ∀ T : Temperature, T.val < t → 0 < lowerCondensateDensity law ρ T}

/-- The supremum of temperatures with positive upper condensate density. -/
def upperCriticalTemperature (law : OccupationLaw) (ρ : ℝ) : ℝ :=
  sSup (Subtype.val '' {T : Temperature | 0 < upperCondensateDensity law ρ T})

theorem criticalTemperature_bounds (law : OccupationLaw) {ρ lo hi : ℝ} (hρ : 0 < ρ)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hlower : ∀ T : Temperature, T.val ≤ lo → 0 < lowerCondensateDensity law ρ T)
    (hupper : ∀ T : Temperature, hi ≤ T.val → upperCondensateDensity law ρ T = 0) :
    lowerCriticalTemperature law ρ ∈ Set.Icc lo hi ∧
      upperCriticalTemperature law ρ ∈ Set.Icc lo hi := by
  let L := {t : ℝ | ∀ T : Temperature, T.val < t → 0 < lowerCondensateDensity law ρ T}
  let U := Subtype.val '' {T : Temperature | 0 < upperCondensateDensity law ρ T}
  have hLlo : lo ∈ L := fun T hT ↦ hlower T hT.le
  have hUlo : lo ∈ U := by
    refine ⟨⟨lo, hlo⟩, ?_, rfl⟩
    exact (hlower ⟨lo, hlo⟩ le_rfl).trans_le
      (lowerCondensateDensity_le_upperCondensateDensity law hρ.le ⟨lo, hlo⟩)
  have hLhi : ∀ t ∈ L, t ≤ hi := by
    intro t ht
    apply le_of_not_gt
    intro h
    have hpos := ht ⟨hi, hhi⟩ h
    have hle := lowerCondensateDensity_le_upperCondensateDensity law hρ.le ⟨hi, hhi⟩
    rw [hupper ⟨hi, hhi⟩ le_rfl] at hle
    exact (not_lt_of_ge hle) hpos
  have hUhi : ∀ t ∈ U, t ≤ hi := by
    rintro _ ⟨T, hT, rfl⟩
    apply le_of_not_gt
    intro h
    change 0 < upperCondensateDensity law ρ T at hT
    exact hT.ne' (hupper T h.le)
  exact ⟨⟨le_csSup ⟨hi, hLhi⟩ hLlo, csSup_le ⟨lo, hLlo⟩ hLhi⟩,
    ⟨le_csSup ⟨hi, hUhi⟩ hUlo, csSup_le ⟨lo, hUlo⟩ hUhi⟩⟩

theorem criticalTemperature_ratios_eventually (law : OccupationLaw)
    (hlower : ZeroModeLowerEstimate law) (hnormal : NormalPhaseCountEstimate law)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      lowerCriticalTemperature law ρ / idealTemperature ρ ∈ Set.Icc (1 - ε) (1 + ε) ∧
      upperCriticalTemperature law ρ / idealTemperature ρ ∈ Set.Icc (1 - ε) (1 + ε) := by
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
    lowerCondensateDensity_pos_below_ideal law hlower hε hε₁,
    upperCondensateDensity_eq_zero_above_ideal law hnormal hε] with ρ hρ hL hU
  have hid := idealTemperature_pos hρ
  have hlo := mul_pos (sub_pos.mpr hε₁) hid
  have hhi := mul_pos (add_pos zero_lt_one hε) hid
  have bounds := criticalTemperature_bounds law hρ hlo hhi hL hU
  exact ⟨⟨(le_div_iff₀ hid).2 bounds.1.1, (div_le_iff₀ hid).2 bounds.1.2⟩,
    ⟨(le_div_iff₀ hid).2 bounds.2.1, (div_le_iff₀ hid).2 bounds.2.2⟩⟩

theorem tendsto_criticalTemperature_ratios (law : OccupationLaw)
    (hlower : ZeroModeLowerEstimate law) (hnormal : NormalPhaseCountEstimate law) :
    Tendsto (fun ρ ↦ lowerCriticalTemperature law ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ ↦ upperCriticalTemperature law ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) := by
  have hcontrol {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        dist (lowerCriticalTemperature law ρ / idealTemperature ρ) 1 < ε ∧
        dist (upperCriticalTemperature law ρ / idealTemperature ρ) 1 < ε := by
    let δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    filter_upwards [criticalTemperature_ratios_eventually law hlower hnormal hδ hδ₁] with ρ h
    have hdist {x : ℝ} (hx : x ∈ Set.Icc (1 - δ) (1 + δ)) : dist x 1 < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨hdist h.1, hdist h.2⟩
  exact ⟨Metric.tendsto_nhds.2 (fun _ hε ↦ (hcontrol hε).mono (fun _ h ↦ h.1)),
    Metric.tendsto_nhds.2 (fun _ hε ↦ (hcontrol hε).mono (fun _ h ↦ h.2))⟩

end
end BoseEinstein
