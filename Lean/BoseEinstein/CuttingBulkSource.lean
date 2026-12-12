import BoseEinstein.CuttingCanonicalAsymptotics
import BoseEinstein.CuttingTilingBounds

/-!
# Dirichlet cell mixtures from periodic boxes near the lower limit
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- Canonical free energy per unit volume. -/
def canonicalSpecificFreeEnergy (b : Box) (v : Interaction) (T : Temperature) : ℝ :=
  canonicalFreeEnergy b v T / b.volume

/-- Lower thermodynamic limit of the canonical free energy per unit volume. -/
def canonicalBulkFreeEnergy (v : Interaction) (T : Temperature) (d : ℝ) : ℝ :=
  liminf (fun b ↦ canonicalSpecificFreeEnergy b v T) (thermodynamic d)

theorem eventually_particles_le_density_volume {d D : ℝ} (hd : d < D) :
    ∀ᶠ b in thermodynamic d, (b.particles : ℝ) ≤ D * b.volume :=
  ((tendsto_order.1 (tendsto_density_thermodynamic d)).2 D hd).mono
    (fun b hb ↦ (div_le_iff₀ b.volume_pos).1 hb.le)

theorem exists_eventually_canonicalSpecificFreeEnergy_bounds (v : Interaction) (T : Temperature)
    {r D d : ℝ} (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1)
    (hd : d ∈ Ioo 0 D) :
    ∃ C > (0 : ℝ), ∀ᶠ b in thermodynamic d, 0 < interactionPartitionFunction b v T ∧
       |canonicalSpecificFreeEnergy b v T| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_fixedDensity_canonical_energy_bounds v T hr (hd.1.trans hd.2) hPacking
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic d)) 1,
    (tendsto_atTop.1 (tendsto_side_thermodynamic d)) (6 * r), eventually_particles_le_density_volume hd.2]
    with b h₁ h₂ hN
  obtain ⟨hZ, hF, _⟩ := h b h₁ h₂ hN
  refine ⟨hZ, ?_⟩
  rw [canonicalSpecificFreeEnergy, abs_div, abs_of_pos b.volume_pos]
  exact (div_le_iff₀ b.volume_pos).2 hF

theorem tendsto_cuttingCell_volumeFraction {α : Type*} {l : Filter α}
    (L : α → SideLength) (gap : ℝ) (hL : Tendsto (fun a ↦ (L a).val) l atTop) :
    Tendsto (fun a ↦ (L a).val ^ 3 / ((L a).val + gap) ^ 3) l (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp hL
  have h : Tendsto (fun a ↦ 1 + gap * (L a).val⁻¹) l (𝓝 1) := by
    simpa only [mul_zero, add_zero, Function.comp_apply] using tendsto_const_nhds.add (hi.const_mul gap)
  have hc := (h.inv₀ (by norm_num)).pow 3
  simp only [inv_one, one_pow] at hc
  refine hc.congr (fun a ↦ ?_)
  have hSide := (L a).property.ne'
  change (1 + gap * (L a).val⁻¹)⁻¹ ^ 3 = (L a).val ^ 3 / ((L a).val + gap) ^ 3
  rw [← div_pow]
  congr 1
  rw [← div_eq_mul_inv, ← div_self hSide]
  rw [← add_div, inv_div]

set_option maxHeartbeats 1600000 in
/-- Fixed cells with corridors of width `gap` can approximate the lower
thermodynamic free energy and prescribed particle density arbitrarily well. -/
theorem exists_cuttingDirichlet_source_of_bulk_liminf (v : Interaction) (T : Temperature)
    {r D d gap η : ℝ} (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1)
    (hd : d ∈ Ioo 0 D) (hg : 0 ≤ gap) (hη : 0 < η) :
    ∃ (b : Box) (p : Fin (b.particles + 1) → ℝ),
      (∀ n, 0 ≤ p n) ∧ (∑ n, p n) = 1 ∧
      (∀ n, 0 < p n → 0 < cuttingDirichletPartitionFunction ⟨n.val, b.side⟩ v (Real.sqrt b.side.val) T) ∧
      |(∑ n, p n * (n.val : ℝ)) / (b.side.val + gap) ^ 3 - d| ≤ η ∧
      (∑ n, p n * cuttingDirichletFreeEnergy ⟨n.val, b.side⟩ v (Real.sqrt b.side.val) T) /
        (b.side.val + gap) ^ 3 ≤ canonicalBulkFreeEnergy v T d + η := by
  let _ := thermodynamic_neBot hd.1.le
  obtain ⟨C, hC, hBounds⟩ := exists_eventually_canonicalSpecificFreeEnergy_bounds v T hr hPacking hd
  let sf (b : Box) := canonicalSpecificFreeEnergy b v T
  have hUpper : IsBoundedUnder (· ≤ ·) (thermodynamic d) sf :=
    isBoundedUnder_of_eventually_le (hBounds.mono (fun _ h ↦ (abs_le.1 h.2).2))
  have hFrequent : ∃ᶠ b in thermodynamic d, sf b < canonicalBulkFreeEnergy v T d + η / 3 :=
    frequently_lt_of_liminf_lt hUpper.isCoboundedUnder_ge
      (lt_add_of_pos_right _ (by positivity))
  have hCut := eventually_canonical_dirichletSectors_of_large_box id v T (hd.1.trans hd.2).le
    (tendsto_side_thermodynamic d) (eventually_particles_le_density_volume hd.2)
    (hBounds.mono (fun _ h ↦ h.1)) (show 0 < η / 3 by positivity)
  let q := η / (3 * (C + d + 1))
  have hq : 0 < q := div_pos hη (by linarith [hd.1])
  have hRatio := Metric.tendsto_nhds.1 (tendsto_cuttingCell_volumeFraction Box.side gap (tendsto_side_thermodynamic d)) q hq
  have hDensity := Metric.tendsto_nhds.1 (tendsto_density_thermodynamic d) (η / 3) (by positivity)
  have hAll := hFrequent.and_eventually (hBounds.and (hCut.and (hRatio.and hDensity)))
  obtain ⟨b, hbLow, hbBounds, ⟨p, hp, hp₁, hpZ, hLoss₀, hLoss, hCost⟩, hbRatio, hbDensity⟩ := hAll.exists
  let P := (b.side.val + gap) ^ 3
  let a := b.volume / P
  let m := ∑ n, p n * (n.val : ℝ)
  let E := ∑ n, p n * cuttingDirichletFreeEnergy ⟨n.val, b.side⟩ v (Real.sqrt b.side.val) T
  have hP : 0 < P := pow_pos (add_pos_of_pos_of_nonneg b.side.property hg) 3
  have ha : 0 ≤ a := div_nonneg b.volume_pos.le hP.le
  have ha₁ : a ≤ 1 := by
    apply (div_le_iff₀ hP).2
    rw [one_mul]
    exact pow_le_pow_left₀ b.side.property.le (le_add_of_nonneg_right hg) 3
  have hSplit (x : ℝ) : x / P = a * (x / b.volume) := by
    dsimp only [a]
    field_simp [b.volume_pos.ne', hP.ne']
  have hClose (x : ℝ) (hx : |x| ≤ C + d) : |a * x - x| ≤ η / 3 := by
    have hh : |a - 1| ≤ q := by simpa only [Real.dist_eq, a, P, Box.volume] using hbRatio.le
    rw [← sub_one_mul, abs_mul]
    calc
      _ ≤ q * |x| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ ≤ q * (C + d + 1) := mul_le_mul_of_nonneg_left (hx.trans (by linarith)) hq.le
      _ = η / 3 := by
        dsimp only [q]
        field_simp [show C + d + 1 ≠ 0 by linarith [hd.1]]
  have hDm : |m / b.volume - b.density| ≤ η / 3 := by
    rw [abs_sub_comm, Box.density, ← sub_div]
    exact (abs_of_nonneg hLoss₀).trans_le hLoss
  have hd' : |b.density - d| ≤ η / 3 := by
    simpa only [Real.dist_eq] using hbDensity.le
  refine ⟨b, p, hp, hp₁, hpZ, ?_, ?_⟩
  · change |m / P - d| ≤ η
    rw [hSplit]
    have hA : |a * (m / b.volume) - a * d| ≤ η / 3 + η / 3 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans
        ((abs_sub_le _ b.density _).trans (add_le_add hDm hd'))
    have hB := hClose d (by rw [abs_of_pos hd.1]; linarith)
    exact (abs_sub_le _ (a * d) _).trans (by linarith only [hA, hB])
  · change E / P ≤ canonicalBulkFreeEnergy v T d + η
    have hE₁ : E / b.volume ≤ sf b + η / 3 := hCost
    have hR := (abs_le.1 (hClose (sf b) (hbBounds.2.trans (by linarith [hd.1])))).2
    have hS := mul_le_of_le_one_left (by positivity : 0 ≤ η / 3) ha₁
    rw [hSplit]
    exact (mul_le_mul_of_nonneg_left hE₁ ha).trans (by rw [mul_add]; linarith only [hR, hS, hbLow])

end
end BoseEinstein
