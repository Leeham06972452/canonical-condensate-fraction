import BoseEinstein.LocalEquilibriumGlobalSupport
import BoseEinstein.CanonicalVacuumSupportingLine
import BoseEinstein.CanonicalObservationTrace
import BoseEinstein.HardSpherePartitionRatioLower

/-! # A canonical supporting line for removing particles -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere
open scoped Topology
open private hardSphereDomain_nonempty_of_partition_pos from BoseEinstein.CanonicalObservationTrace

noncomputable section

private theorem eventually_specificFreeEnergy_add_idealPressure_ge_neg_of_packing
    (v : Interaction) (T : Temperature) (hp : CanonicalPacking v 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, (b.withParticles j).density ≤ (5 / 4 : ℝ) →
      -ε ≤ canonicalSpecificFreeEnergy (b.withParticles j) v T + canonicalIdealPressure T := by
  let β := scaledInverseTemperature 1 T
  have hβ : 0 < β := scaledInverseTemperature_pos zero_lt_one T
  let m := ε / (5 * T.val * β)
  have hm : 0 < m := div_pos hε (mul_pos (mul_pos (by norm_num) T.property) hβ)
  have hMass : T.val * (β * m * (5 / 4)) = ε / 4 := by
    dsimp only [m]
    field_simp [T.property.ne', hβ.ne']
  have hPressure := massiveIdealContinuumLogPressure_le hβ hm.le
  have hIdealLim := tendsto_massiveIdealLogPartition_per_volume 1 hβ hm
  have hIdeal := (tendsto_order.1 hIdealLim).2
    (idealContinuumLogPressure β + ε / (2 * T.val))
    (hPressure.trans_lt (lt_add_of_pos_right _ (div_pos hε (mul_pos (by norm_num) T.property))))
  have hAdmissible : ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, (b.withParticles j).density ≤ (5 / 4 : ℝ) →
      ∀ a, v = .hardSphere a → (hardSphereDomain (b.withParticles j) a.val).Nonempty := by
    cases v with
    | bounded w => exact Eventually.of_forall fun b j _ a h ↦ by cases h
    | hardSphere a =>
      have hPack : 8 * 3 * (20 * a.val) ^ 3 ≤ 1 := hp
      filter_upwards [(tendsto_side_thermodynamic 1).eventually (eventually_ge_atTop (20 * a.val))]
        with b hSide j hj a' ha'
      obtain rfl := Interaction.hardSphere.inj ha'
      exact hardSphereDomain_nonempty_of_partition_pos (b.withParticles j) a T
        (hardSpherePartitionFunction_pos_of_dilute_density (b.withParticles j) a T hPack hSide
          ((div_le_iff₀ b.volume_pos).1 (hj.trans (by norm_num))))
  filter_upwards [hIdeal, hAdmissible] with b hb hAd j hj
  have hF := canonicalSpecificFreeEnergy_ge_massiveIdeal (b.withParticles j) v T hm (hAd j hj)
  dsimp only at hF
  have hBetaMass : T.val * (β * m * (b.withParticles j).density) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (mul_nonneg hβ.le hm.le)) T.property.le).trans_eq hMass
  have hBound := mul_le_mul_of_nonneg_left hb.le T.property.le
  have hTerm : T.val * (ε / (2 * T.val)) = ε / 2 := by field_simp [T.property.ne']
  change -T.val * (β * m * (b.withParticles j).density + massiveIdealLogPartition b.side β m / b.volume) ≤ _ at hF
  simp only [mul_add, neg_mul] at hF
  rw [mul_add, hTerm] at hBound
  change -ε ≤ _ + T.val * idealContinuumLogPressure β
  linarith only [hF, hBound, hBetaMass, hε]

/-- At fixed temperature, upper estimates at densities one and two bound
all downward particle-number secants at density one, including removal
of every particle. -/
theorem eventually_canonicalFreeEnergy_sub_of_bulkUpper (v : Interaction) (T : Temperature)
    (hp : CanonicalPacking v 3) {M : ℝ} (hM : 0 < M)
    (hOne : canonicalBulkFreeEnergy v T 1 + canonicalIdealPressure T ≤ M)
    (hTwo : canonicalBulkFreeEnergy v T 2 + canonicalIdealPressure T ≤ M) :
    ∀ᶠ b in thermodynamic 1, ∀ k ≤ b.particles,
      canonicalFreeEnergy b v T - (12 * M) * k ≤ canonicalFreeEnergy (b.withParticles (b.particles - k)) v T := by
  obtain ⟨hConvex, hLimits⟩ := canonicalPacking_bulk_limits v T hp
  let P := canonicalIdealPressure T
  have hAdj (d : ℝ) (hd : d ∈ Icc (1 / 2 : ℝ) (5 / 4)) :
      ∀ᶠ B in thermodynamic d, canonicalAdjacentFreeEnergy B v T ≤ 12 * M := by
    have hd' : d ∈ Ioo (0 : ℝ) 3 := ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
    have h2 : (2 : ℝ) ∈ Ioo 0 3 := by norm_num
    have hLt : d < 2 := hd.2.trans_lt (by norm_num)
    have hSlope := hConvex.deriv_le_slope hd' h2 hLt (hLimits d hd').2.1.differentiableAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hLt)] at hSlope
    have hLow := canonicalBulkFreeEnergy_add_idealPressure_nonneg v T hp hd'
    have hUpper : deriv (canonicalBulkFreeEnergy v T) d ≤ 2 * M := by
      by_contra! hBad
      have hMul := mul_lt_mul_of_pos_right hBad (sub_pos.mpr hLt)
      have hC := mul_le_mul_of_nonneg_left (show (3 / 4 : ℝ) ≤ 2 - d by linarith only [hd.2])
        (show 0 ≤ 2 * M by positivity)
      linarith only [hSlope, hLow, hTwo, hMul, hC, hM]
    exact ((tendsto_order.1 (hLimits d hd').2.2).2 _ (hUpper.trans_lt (by linarith only [hM]))).mono
      fun _ hb ↦ hb.le
  obtain ⟨L, hL⟩ := exists_sideThreshold_of_thermodynamic_on_compact isCompact_Icc hAdj
  have hDensityAbove : ∀ᶠ b in thermodynamic 1, (3 / 4 : ℝ) ≤ b.density :=
    ((tendsto_order.1 (tendsto_density_thermodynamic 1)).1 _ (by norm_num)).mono fun _ h ↦ h.le
  have hDensityBelow : ∀ᶠ b in thermodynamic 1, b.density ≤ (5 / 4 : ℝ) :=
    ((tendsto_order.1 (tendsto_density_thermodynamic 1)).2 _ (by norm_num)).mono fun _ h ↦ h.le
  have hAtOne : (1 : ℝ) ∈ Ioo 0 3 := by norm_num
  have hRef : ∀ᶠ b in thermodynamic 1, canonicalSpecificFreeEnergy b v T + P ≤ 2 * M :=
    ((tendsto_order.1 ((hLimits 1 hAtOne).1.add_const P)).2 _
      (hOne.trans_lt (by linarith only [hM]))).mono fun _ h ↦ h.le
  filter_upwards [(tendsto_side_thermodynamic 1).eventually (eventually_ge_atTop L), hDensityAbove,
    hDensityBelow, hRef, eventually_specificFreeEnergy_add_idealPressure_ge_neg_of_packing v T hp hM]
    with b hb hAbove hBelow hF hLower k hk
  let j := b.particles - k
  have hj : j ≤ b.particles := Nat.sub_le _ _
  have hN : (b.particles : ℝ) - j = k := by dsimp only [j]; rw [Nat.cast_sub hk]; ring
  by_cases hNear : (1 / 2 : ℝ) ≤ (b.withParticles j).density
  · have hSteps (i : ℕ) (hi : j < i) (hi' : i ≤ b.particles) :
        canonicalFreeEnergy (b.withParticles i) v T - canonicalFreeEnergy (b.withParticles (i - 1)) v T ≤ 12 * M := by
      have hiDensity : (b.withParticles j).density ≤ (b.withParticles i).density :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) b.volume_pos.le
      have hiDensity' : (b.withParticles i).density ≤ b.density :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hi') b.volume_pos.le
      exact hL (b.withParticles i) hb ⟨hNear.trans hiDensity, hiDensity'.trans hBelow⟩
    have hS (n : ℕ) (hjn : j ≤ n) (hn : n ≤ b.particles) :
        canonicalFreeEnergy (b.withParticles n) v T - canonicalFreeEnergy (b.withParticles j) v T ≤
          12 * M * ((n : ℝ) - j) := by
      induction n, hjn using Nat.le_induction with
      | base => simp
      | succ n hjn ih =>
        have hP := ih (by omega)
        have hNext := hSteps (n + 1) (by omega) hn
        rw [Nat.add_sub_cancel] at hNext
        rw [Nat.cast_succ]
        linarith only [hP, hNext]
    have hS' := hS b.particles hj le_rfl
    rw [hN, show b.withParticles b.particles = b by cases b; rfl] at hS'
    linarith only [hS']
  · have hDensity : (b.withParticles j).density ≤ (5 / 4 : ℝ) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) b.volume_pos.le).trans hBelow
    have hL' := hLower j hDensity
    have hDiff : canonicalSpecificFreeEnergy b v T - canonicalSpecificFreeEnergy (b.withParticles j) v T ≤ 3 * M := by
      dsimp only [P] at hF
      linarith only [hF, hL']
    have hCost : (1 / 4 : ℝ) * b.volume ≤ k := by
      have hGap : (1 / 4 : ℝ) ≤ b.density - (b.withParticles j).density := by
        linarith only [hAbove, le_of_not_ge hNear]
      change (1 / 4 : ℝ) ≤ (b.particles : ℝ) / b.volume - (j : ℝ) / b.volume at hGap
      rw [← sub_div, hN] at hGap
      exact (le_div_iff₀ b.volume_pos).1 hGap
    change canonicalFreeEnergy b v T / b.volume - canonicalFreeEnergy (b.withParticles j) v T / b.volume ≤ _ at hDiff
    rw [← sub_div, div_le_iff₀ b.volume_pos] at hDiff
    have hScaled := mul_le_mul_of_nonneg_left hCost (show 0 ≤ 12 * M by positivity)
    linarith only [hDiff, hScaled]

end
end BoseEinstein
