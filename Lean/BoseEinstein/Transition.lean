import BoseEinstein.Limits

/-!
# Condensate densities on either side of the ideal temperature

These are the two fixed-density conclusions of Corollary 2. Below the
ideal temperature the zero-mode lower bound suffices. Above it the
volume-independent bound on the expected zero-mode count is the
additional estimate needed to obtain exact vanishing.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

def condensateDensity (law : OccupationLaw) (b : Box) (T : Temperature) : ℝ :=
  b.density * meanFraction law b T 0

def lowerCondensateDensity (law : OccupationLaw) (ρ : ℝ) (T : Temperature) : ℝ :=
  liminf (fun b ↦ condensateDensity law b T) (thermodynamic ρ)

def upperCondensateDensity (law : OccupationLaw) (ρ : ℝ) (T : Temperature) : ℝ :=
  limsup (fun b ↦ condensateDensity law b T) (thermodynamic ρ)

theorem condensateDensity_nonneg (law : OccupationLaw) (b : Box) (T : Temperature) :
    0 ≤ condensateDensity law b T :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) b.volume_pos.le) (meanFraction_nonneg law b T 0)

theorem condensateDensity_le_density (law : OccupationLaw) (b : Box) (T : Temperature) :
    condensateDensity law b T ≤ b.density :=
  mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) b.volume_pos.le)
    (meanFraction_le_one law b T 0)

theorem lowerCondensateDensity_pos_of_eventually_mean_ge (law : OccupationLaw) {ρ : ℝ}
    (hρ : 0 < ρ) (T : Temperature) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ b in thermodynamic ρ, c ≤ meanFraction law b T 0) :
    0 < lowerCondensateDensity law ρ T := by
  let := thermodynamic_neBot hρ.le
  have habove : ∀ᶠ b in thermodynamic ρ, ρ / 2 < b.density :=
    (tendsto_order.1 (tendsto_density_thermodynamic ρ)).1 _ (by linarith)
  have hbelow : ∀ᶠ b in thermodynamic ρ, condensateDensity law b T ≤ ρ + 1 :=
    ((tendsto_order.1 (tendsto_density_thermodynamic ρ)).2 _ (by linarith)).mono
      (fun b hb ↦ (condensateDensity_le_density law b T).trans hb.le)
  have hpos : 0 < (ρ / 2) * c := by positivity
  refine hpos.trans_le (le_liminf_of_le
    (isCoboundedUnder_ge_of_eventually_le _ hbelow) ?_)
  filter_upwards [habove, h] with b hb hcb
  exact mul_le_mul hb.le hcb hc.le (lt_trans (by positivity : 0 < ρ / 2) hb).le

/-- At a fixed density and temperature, a volume-independent bound on
the expected count in mode zero implies zero upper condensate density. -/
theorem upperCondensateDensity_eq_zero_of_count_bound (law : OccupationLaw) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (T : Temperature) {C : ℝ}
    (h : ∀ᶠ b in thermodynamic ρ, (b.particles : ℝ) * meanFraction law b T 0 ≤ C) :
    upperCondensateDensity law ρ T = 0 := by
  let := thermodynamic_neBot hρ
  have hvolume : Tendsto Box.volume (thermodynamic ρ) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic ρ)
  have hbound : Tendsto (fun b ↦ C / b.volume) (thermodynamic ρ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hvolume)
  have hu : ∀ᶠ b in thermodynamic ρ, condensateDensity law b T ≤ C / b.volume := by
    filter_upwards [h] with b hb
    have heq : condensateDensity law b T =
        ((b.particles : ℝ) * meanFraction law b T 0) / b.volume := by
      unfold condensateDensity Box.density
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hb b.volume_pos.le
  have ht : Tendsto (fun b ↦ condensateDensity law b T) (thermodynamic ρ) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun b ↦ condensateDensity_nonneg law b T) hu hbound
  exact ht.limsup_eq

theorem lowerCondensateDensity_pos_below_ideal (law : OccupationLaw)
    (hlower : ZeroModeLowerEstimate law) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
      T.val ≤ (1 - ε) * idealTemperature ρ → 0 < lowerCondensateDensity law ρ T := by
  let gap := 1 - (1 - ε) ^ (3 / 2 : ℝ)
  have hgap : 0 < gap := sub_pos.mpr (Real.rpow_lt_one (by linarith) (by linarith) (by norm_num))
  have hhalf : 0 < gap / 2 := by positivity
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hlower (gap / 2) hhalf] with ρ hρ h
  intro T hT
  have htid := idealTemperature_pos hρ
  have hratio : T.val / idealTemperature ρ ≤ 1 - ε := (div_le_iff₀ htid).2 hT
  have hpow := Real.rpow_le_rpow (div_nonneg T.property.le htid.le) hratio
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have htarget : gap ≤ idealFraction ρ T := (sub_le_sub_left hpow 1).trans (le_max_left _ _)
  apply lowerCondensateDensity_pos_of_eventually_mean_ge law hρ T hhalf
  filter_upwards [h T] with b hb
  linarith

/-- The normal-phase input from Proposition 3, with a bound allowed to
depend on the fixed density and temperature. -/
def NormalPhaseCountEstimate (law : OccupationLaw) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
    (1 + ε) * idealTemperature ρ ≤ T.val →
      ∃ C : ℝ, ∀ᶠ b in thermodynamic ρ, (b.particles : ℝ) * meanFraction law b T 0 ≤ C

theorem upperCondensateDensity_eq_zero_above_ideal (law : OccupationLaw)
    (hnormal : NormalPhaseCountEstimate law) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
      (1 + ε) * idealTemperature ρ ≤ T.val → upperCondensateDensity law ρ T = 0 := by
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), hnormal ε hε] with ρ hρ h
  intro T hT
  obtain ⟨_, hC⟩ := h T hT
  exact upperCondensateDensity_eq_zero_of_count_bound law (le_of_lt hρ) T hC

end
end BoseEinstein
