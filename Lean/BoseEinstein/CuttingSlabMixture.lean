import BoseEinstein.CuttingSlabReserve
import BoseEinstein.CuttingReserve

/-!
# Thermodynamic comparison with a prescribed mixture of separated cells
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

private theorem sum_slabAllocation_error {k : ℕ} (f g : Fin k → ℝ) {V δ : ℝ}
    (h : ∀ j, |f j / V - g j| ≤ δ) :
    |(∑ j, f j) / V - ∑ j, g j| ≤ (k : ℝ) * δ := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j))

set_option maxHeartbeats 2200000 in
/-- Finite mixtures of Dirichlet cells bound the specific canonical free
energy. The final slab takes the exact particle difference. -/
theorem eventually_canonicalFreeEnergy_le_slabMixture
    {k : ℕ} {I : Fin k → Type*} [∀ j, Fintype (I j)]
    (v : Interaction) (T : Temperature)
    (L : Fin k → SideLength) (width θ : Fin k → ℝ) (R : SideLength)
    {gap d D ξ ε : ℝ} (hGap : confinementRange v < gap)
    (hd : 0 < d) (hD : d ≤ D) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hε : 0 < ε)
    (hPacking : 2 * D * (R.val + gap) ^ 3 < 1)
    (hWidth : ∀ j, 0 < width j) (hθ : ∀ j, 0 ≤ θ j) (hθ₁ : ∑ j, θ j = 1)
    (particles : ∀ j, I j → ℕ) (p : ∀ j, I j → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) (hp₁ : ∀ j, ∑ i, p j i = 1)
    (hZ : ∀ j i, 0 < cuttingDirichletPartitionFunction ⟨particles j i, L j⟩ v (width j) T)
    (hDensity : |(∑ j, θ j / ((L j).val + gap) ^ 3 * ∑ i, p j i * (particles j i : ℝ)) - d| ≤ ξ * d / 8) :
    ∀ᶠ b in thermodynamic d, 0 < interactionPartitionFunction b v T ∧
      canonicalFreeEnergy b v T / b.volume ≤
        (1 - ξ) * (∑ j, θ j / ((L j).val + gap) ^ 3 * ∑ i,
          p j i * cuttingDirichletFreeEnergy ⟨particles j i, L j⟩ v (width j) T) +
        ε + 2 * D * ξ * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T) := by
  classical
  let fraction (j : Fin k) := (1 - ξ) * θ j
  let δ := min ε (ξ * d / 8) / ((k : ℝ) + 1)
  let cost (j : Fin k) (i : I j) :=
    cuttingDirichletFreeEnergy ⟨particles j i, L j⟩ v (width j) T
  let reserveCost := cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T
  have hg := (confinementRange_pos v).trans hGap
  have hfrac (j : Fin k) : 0 ≤ fraction j := mul_nonneg (sub_nonneg.2 hξ₁.le) (hθ j)
  have hAllFrac : (∑ j, fraction j) + ξ ≤ 1 := by
    simp only [fraction, ← Finset.mul_sum, hθ₁, mul_one]
    linarith
  have hδ : 0 < δ := div_pos (lt_min hε (by positivity)) (by positivity)
  have hδbound : (k : ℝ) * δ ≤ min ε (ξ * d / 8) := by
    calc
      _ ≤ ((k : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := by dsimp only [δ]; field_simp
  have hSlabs (j : Fin k) := (tendsto_side_thermodynamic d).eventually
    (eventually_exists_cuttingSlab_sectorAllocation (p j) (hp j) (hp₁ j)
      (fun i ↦ (particles j i : ℝ)) (cost j) (hfrac j) (add_pos (L j).property hg) hδ)
  have hSize (s : SideLength) : ∀ᶠ b in thermodynamic d,
      s.val ≤ b.side.val / 2 ∧ s.val + confinementRange v < b.side.val := by
    filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic d))
      (2 * s.val + confinementRange v + 1)] with b hb
    exact ⟨by linarith [confinementRange_pos v], by linarith [s.property]⟩
  have hRp : 0 < R.val + gap := add_pos R.property hg
  have hRCrit : 2 * D * ξ < ξ / (R.val + gap) ^ 3 := by
    apply (lt_div_iff₀ (pow_pos hRp 3)).2
    calc
      _ = ξ * (2 * D * (R.val + gap) ^ 3) := by ring
      _ < ξ * 1 := mul_lt_mul_of_pos_left hPacking hξ
      _ = ξ := mul_one _
  have hRCount := (tendsto_side_thermodynamic d).eventually
    ((tendsto_order.1 (tendsto_cuttingSlabGrid_card_div_volume hξ.le hRp)).1 _ hRCrit)
  have hTarget := Metric.tendsto_nhds.1 (tendsto_density_thermodynamic d) (ξ * d / 4) (by positivity)
  filter_upwards [Filter.eventually_all.2 hSlabs, Filter.eventually_all.2 (fun j ↦ hSize (L j)),
    hSize R, hRCount, hTarget] with b hb hbSize hbRSize hbRCount hbTarget
  choose allocation hCapacity hN hCost using hb
  let M := ∑ j, ∑ i, allocation j i * particles j i
  let V := b.volume
  have hV : 0 < V := b.volume_pos
  have hMcast : (M : ℝ) = ∑ j, ∑ i, (allocation j i : ℝ) * (particles j i : ℝ) := by
    simp only [M, Nat.cast_sum, Nat.cast_mul]
  have hSum (f : ∀ j, I j → ℝ)
      (hf : ∀ j, |(∑ i, (allocation j i : ℝ) * f j i) / V -
        fraction j / ((L j).val + gap) ^ 3 * ∑ i, p j i * f j i| ≤ δ) :
      |(∑ j, ∑ i, (allocation j i : ℝ) * f j i) / V -
        (1 - ξ) * ∑ j, θ j / ((L j).val + gap) ^ 3 * ∑ i, p j i * f j i| ≤
          min ε (ξ * d / 8) := by
    have h := (sum_slabAllocation_error _ _ hf).trans hδbound
    have heq : (∑ j, fraction j / ((L j).val + gap) ^ 3 * ∑ i, p j i * f j i) =
        (1 - ξ) * ∑ j, θ j / ((L j).val + gap) ^ 3 * ∑ i, p j i * f j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by dsimp only [fraction]; ring)
    rw [heq] at h
    exact h
  have hN₁ := hSum (fun j i ↦ (particles j i : ℝ)) hN
  have hCost₁ := hSum cost hCost
  have hM : |(M : ℝ) / V - (1 - ξ) * d| ≤ ξ * d / 4 := by
    let q := ∑ j, θ j / ((L j).val + gap) ^ 3 * ∑ i, p j i * (particles j i : ℝ)
    have h₁ : |(M : ℝ) / V - (1 - ξ) * q| ≤ ξ * d / 8 := by
      rw [hMcast]
      exact hN₁.trans (min_le_right _ _)
    have h₂ : |(1 - ξ) * q - (1 - ξ) * d| ≤ ξ * d / 8 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hξ₁.le)]
      exact (mul_le_mul_of_nonneg_left hDensity (by linarith)).trans
        (mul_le_of_le_one_left (by positivity) (by linarith))
    exact (abs_sub_le _ ((1 - ξ) * q) _).trans (by linarith only [h₁, h₂])
  have hScale {x y : ℝ} (h : |x / V - y| ≤ ξ * d / 4) :
      |x - y * V| ≤ ξ * d / 4 * V := by
    have heq : (x - y * V) / V = x / V - y := by field_simp
    rw [← heq, abs_div, abs_of_pos hV] at h
    exact (div_le_iff₀ hV).1 h
  have hTarget' : |(b.particles : ℝ) / V - d| ≤ ξ * d / 4 := by
    simpa only [Real.dist_eq, Box.density, V] using hbTarget.le
  obtain ⟨J, hExact, hJ⟩ := exists_reserve_particle_remainder hd hD hξ hV le_rfl
    (Vreserve := ξ * V) (by nlinarith [mul_pos hξ hV]) (hScale hTarget') (hScale hM)
  have hJR : (J : ℝ) / V ≤ 2 * D * ξ := (div_le_iff₀ hV).2 (hJ.trans_eq (by ring))
  have hJCap : J ≤ Fintype.card (CuttingSlabGrid b.side.val ξ R.val gap) :=
    Nat.cast_le.1 ((div_le_div_iff_of_pos_right hV).1 (hJR.trans hbRCount.le))
  obtain ⟨hZ', hF⟩ := cuttingSlabFreeEnergy_le_withReserve b v T L width fraction gap
    hWidth hfrac hGap hbSize particles allocation hCapacity hZ R ξ J hξ.le hAllFrac hbRSize hJCap hExact
  have hE : (∑ j, ∑ i, (allocation j i : ℝ) * cost j i) / V ≤
      (1 - ξ) * (∑ j, θ j / ((L j).val + gap) ^ 3 * ∑ i, p j i * cost j i) + ε := by
    linarith only [(abs_le.1 (hCost₁.trans (min_le_left _ _))).2]
  have hR : (J : ℝ) * reserveCost / V ≤ 2 * D * ξ * max 0 reserveCost := by
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 reserveCost)
      (div_nonneg (Nat.cast_nonneg _) hV.le)).trans (mul_le_mul_of_nonneg_right hJR (le_max_left _ _))
  refine ⟨hZ', ?_⟩
  have hNorm := div_le_div_of_nonneg_right hF hV.le
  rw [add_div] at hNorm
  exact hNorm.trans (by linarith only [hE, hR])

end
end BoseEinstein
