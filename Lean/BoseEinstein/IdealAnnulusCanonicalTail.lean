import BoseEinstein.IdealAnnulusAssembly
import BoseEinstein.IdealAnnulusFreeEnergy
import BoseEinstein.IdealAnnulusPressureSeries

/-!
# From the canonical partition function to the momentum upper tail

A leading-order lower bound on the canonical logarithmic partition
function supplies the interacting input in the finite positive
inverse-temperature case.
-/

namespace BoseEinstein

open Filter InformationTheory MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem eventually_hardSphere_admissible {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : Tendsto ρ l (𝓝 0)) :
    ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      ∀ a, v = .hardSphere a → (hardSphereDomain b a.val).Nonempty := by
  cases v with
  | bounded w =>
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ h ↦ by cases h
  | hardSphere a =>
    have ha : 0 < ((4 * a.val) ^ 3)⁻¹ := inv_pos.2 (pow_pos (mul_pos (by norm_num) a.property) 3)
    filter_upwards [(tendsto_order.1 hρ).2 _ ha] with i hi
    exact (eventually_hardSphereDomain_nonempty a.property hi).mono fun b hb a' h ↦
      (Interaction.hardSphere.inj h) ▸ hb

/-- A leading-order lower bound on the canonical logarithmic partition
function makes the measured relative entropy subextensive. -/
theorem canonicalMeasuredKL_subextensive_of_logPartitionLowerBound {ι : Type*} {l : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ l (𝓝 0))
    (T : ι → Temperature) (m : ι → ℝ) (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    {β₀ : ℝ} (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hPartition : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let β := scaledInverseTemperature (ρ i) (T i)
      idealContinuumLogPressure β ≤
        Real.log (interactionPartitionFunction b v (T i)) / B.volume + ε) :
    ∀ τ > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let D := klDiv (measuredModeCountLaw (canonicalOccupationLaw v) b (T i))
        (massiveIdealReference B.side (scaledInverseTemperature_pos (hρ i) (T i)).le (hm i).le)
      D ≠ ⊤ ∧ D.toReal ≤ τ * B.volume := by
  intro τ hτ
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  have hβm : Tendsto (fun i ↦ β i * m i) l (𝓝 0) := by simpa only [mul_zero] using hβ.mul hm₀
  filter_upwards [(tendsto_order.1 hβm).2 (τ / 6) (by positivity),
    hPartition (τ / 3) (by positivity), eventually_hardSphere_admissible v ρ hρ₀] with i hmass hlow hadm
  let B := scaledBox (hρ i)
  have hB := tendsto_scaledBox (hρ i)
  have hpos := scaledInverseTemperature_pos (hρ i) (T i)
  have hlog := (tendsto_massiveIdealLogPartition_per_volume 1 hpos (hm i)).comp hB
  have htarget : massiveIdealContinuumLogPressure (β i) (m i) < idealContinuumLogPressure (β i) + τ / 3 :=
    (massiveIdealContinuumLogPressure_le hpos (hm i).le).trans_lt (lt_add_of_pos_right _ (by positivity))
  have hden := (tendsto_density_thermodynamic 1).comp hB
  filter_upwards [hlow, hadm, (tendsto_order.1 hlog).2 _ htarget,
    (tendsto_order.1 hden).2 2 one_lt_two] with b hpart ha hpressure hN
  have hV : 0 < (B b).volume := (B b).volume_pos
  have hmass' : (β i * m i * (b.particles : ℝ)) / (B b).volume ≤ τ / 3 := by
    rw [mul_div_assoc]
    change β i * m i * (B b).density ≤ τ / 3
    have hn : (B b).density ≤ 2 := hN.le
    have hβm₀ : 0 ≤ β i * m i := mul_nonneg hpos.le (hm i).le
    calc
      _ ≤ β i * m i * 2 := mul_le_mul_of_nonneg_left hn hβm₀
      _ ≤ _ := by linarith
  have hgap : (β i * m i * (b.particles : ℝ) + massiveIdealLogPartition (B b).side (β i) (m i) -
      Real.log (interactionPartitionFunction b v (T i))) / (B b).volume ≤ τ := by
    rw [sub_div, add_div]
    change massiveIdealLogPartition (B b).side (β i) (m i) / (B b).volume <
      idealContinuumLogPressure (β i) + τ / 3 at hpressure
    change idealContinuumLogPressure (β i) ≤
      Real.log (interactionPartitionFunction b v (T i)) / (B b).volume + τ / 3 at hpart
    linarith only [hmass', hpressure, hpart]
  have hKL := canonicalMeasuredKL_le_freeEnergy_gap b v (T i) (hρ i) (hm i) ha
  exact ⟨hKL.1, hKL.2.trans ((div_le_iff₀ hV).1 hgap)⟩

/-- The Section 12 upper-tail estimate at finite positive inverse
temperature follows from the leading-order lower bound on the interacting
canonical logarithmic partition function. -/
theorem lowMomentumUpperTail_of_logPartitionLowerBound {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (T : ι → Temperature) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hPartition : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let β := scaledInverseTemperature (ρ i) (T i)
      idealContinuumLogPressure β ≤
        Real.log (interactionPartitionFunction b v (T i)) / B.volume + ε) :
    ∀ η > (0 : ℝ), ∀ᶠ i in l, ∃ κ : PositiveCutoff,
      ∀ᶠ b in thermodynamic (ρ i), meanUpperTail (canonicalOccupationLaw v) (ρ i) b (T i) κ.val ≤ η :=
  lowMomentumUpperTail_of_annularEntropy (canonicalOccupationLaw v) ρ hρ T m
    (fun i ↦ (hm i).le) hm₀ hβ₀ hβ
    (canonicalMeasuredKL_subextensive_of_logPartitionLowerBound v ρ hρ hρ₀ T m hm hm₀ hβ hPartition)

end
end BoseEinstein
