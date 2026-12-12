import BoseEinstein.AdjacentFreeEnergyThermodynamic
import BoseEinstein.HardSpherePartitionRatioLower

/-!
# Bulk free-energy secants and the cost of adding a macroscopic span
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

theorem eventually_hardSphere_partitionFunction_pos_through_add_floor
    (a : {a : ℝ // 0 < a}) (T : Temperature) {d D t : ℝ} (ht : 0 ≤ t) (hD : d + t < D)
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∀ᶠ b in thermodynamic d, ∀ i ≤ ⌊t * b.volume⌋₊,
      0 < interactionPartitionFunction (b.withParticles (b.particles + i)) (.hardSphere a) T := by
  let k (b : Box) := ⌊t * b.volume⌋₊
  have hDen : Tendsto (fun b : Box ↦ ((b.particles + k b : ℕ) : ℝ) / b.volume)
      (thermodynamic d) (𝓝 (d + t)) := by
    simpa only [Nat.cast_add, add_div, Box.density, k] using
      (tendsto_density_thermodynamic d).add (tendsto_floor_span d t ht)
  filter_upwards [(tendsto_order.1 hDen).2 D hD,
    (tendsto_atTop.1 (tendsto_side_thermodynamic d)) (20 * a.val)] with b hN hL
  intro i hi
  apply hardSpherePartitionFunction_pos_of_dilute_density (b.withParticles (b.particles + i)) a T hDilute hL
  change (((b.particles + i : ℕ) : ℝ) ≤ D * b.volume)
  exact (Nat.cast_le.mpr (Nat.add_le_add_left hi _)).trans ((div_le_iff₀ b.volume_pos).mp hN.le)

set_option maxHeartbeats 1500000 in
/-- The relative logarithmic cost per particle of adding a fixed
density increment converges to the right bulk secant with the Gibbs sign. -/
theorem tendsto_hardSphere_log_partitionRatio_add_floor
    (a : {a : ℝ // 0 < a}) (T : Temperature) {d D t : ℝ} (hd : 0 < d)
    (ht : 0 < t) (hD : d + t < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    {f : ℝ → ℝ} (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    Tendsto (fun b : Box ↦
      let k := ⌊t * b.volume⌋₊
      Real.log (interactionPartitionFunction (b.withParticles (b.particles + k)) (.hardSphere a) T /
        interactionPartitionFunction b (.hardSphere a) T) / (k : ℝ))
      (thermodynamic d) (𝓝 (-(slope f d (d + t)) / T.val)) := by
  let k (b : Box) := ⌊t * b.volume⌋₊
  let span (b : Box) := (k b : ℝ) / b.volume
  let B (b : Box) := b.withParticles (b.particles + k b)
  let L (b : Box) := canonicalFreeEnergy b (.hardSphere a) T / b.volume
  let R (b : Box) := canonicalFreeEnergy (B b) (.hardSphere a) T / b.volume
  have hs : Tendsto span (thermodynamic d) (𝓝 t) := tendsto_floor_span d t ht.le
  have hB : Tendsto B (thermodynamic d) (thermodynamic (d + t)) := by
    apply tendsto_box_withParticles_of_density
    simpa only [Nat.cast_add, add_div, Box.density] using (tendsto_density_thermodynamic d).add hs
  have hL : Tendsto L (thermodynamic d) (𝓝 (f d)) := hLim d ⟨hd, by linarith⟩
  have hR : Tendsto R (thermodynamic d) (𝓝 (f (d + t))) :=
    (hLim (d + t) ⟨add_pos hd ht, hD⟩).comp hB
  have h := (((hL.sub hR).div hs ht.ne').div tendsto_const_nhds T.property.ne')
  have hEq : ((f d - f (d + t)) / t) / T.val = -(slope f d (d + t)) / T.val := by
    rw [slope_def_field, show d + t - d = t by ring, ← neg_div, neg_sub]
  rw [hEq] at h
  apply h.congr'
  filter_upwards [eventually_hardSphere_partitionFunction_pos_through_add_floor a T ht.le hD hDilute,
    (tendsto_order.1 hs).1 0 ht] with b hb hsb
  have hKb : 0 < k b := Nat.cast_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ b.volume_pos).mp hsb)
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  have hLZ : 0 < interactionPartitionFunction b (.hardSphere a) T := by
    simpa only [Nat.add_zero, hSelf] using hb 0 (Nat.zero_le _)
  have hRZ : 0 < interactionPartitionFunction (B b) (.hardSphere a) T := hb (k b) le_rfl
  change (L b - R b) / span b / T.val =
    Real.log (interactionPartitionFunction (B b) (.hardSphere a) T /
      interactionPartitionFunction b (.hardSphere a) T) / (k b : ℝ)
  rw [Real.log_div hRZ.ne' hLZ.ne']
  dsimp only [L, R, span, canonicalFreeEnergy]
  field_simp [b.volume_pos.ne', T.property.ne', (Nat.cast_pos.mpr hKb : 0 < (k b : ℝ)).ne']
  ring

set_option maxHeartbeats 1300000 in
theorem exists_eventually_hardSphere_log_partitionRatio_add_floor_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {d D : ℝ} (hd : d ∈ Ioo 0 D)
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧ ∀ t ∈ Ioo 0 τ,
      ∀ᶠ b in thermodynamic d,
        let k := ⌊t * b.volume⌋₊
        Real.log (interactionPartitionFunction (b.withParticles (b.particles + k)) (.hardSphere a) T /
          interactionPartitionFunction b (.hardSphere a) T) ≤ C * (k : ℝ) := by
  let K := (f d - f (d / 2)) / (d - d / 2)
  let C := 1 + |(-K) / T.val|
  let τ := D - d
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, τ, hC, sub_pos.mpr hd.2, ?_⟩
  intro t ht
  have htD : d + t < D := by linarith [ht.2]
  have hK : K ≤ slope f d (d + t) := by
    rw [slope_def_field]
    exact hf.slope_mono_adjacent
      (show d / 2 ∈ Ioo 0 D from ⟨by linarith [hd.1], by linarith [hd.1, hd.2]⟩)
      (show d + t ∈ Ioo 0 D from ⟨add_pos hd.1 ht.1, htD⟩)
      (by linarith [hd.1]) (by linarith [ht.1])
  have hSC : -(slope f d (d + t)) / T.val < C := by
    refine (div_le_div_of_nonneg_right (neg_le_neg hK) T.property.le).trans_lt ?_
    exact (le_abs_self _).trans_lt (by dsimp only [C]; linarith)
  have htend := tendsto_hardSphere_log_partitionRatio_add_floor a T hd.1 ht.1 htD hDilute hLim
  have hs := tendsto_floor_span d t ht.1.le
  filter_upwards [(tendsto_order.1 htend).2 C hSC, (tendsto_order.1 hs).1 0 ht.1] with b h hb
  let k := ⌊t * b.volume⌋₊
  have hPos : 0 < (k : ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ b.volume_pos).mp hb
  exact ((div_lt_iff₀ hPos).mp h).le

end
end BoseEinstein
