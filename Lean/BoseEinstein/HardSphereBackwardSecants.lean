import BoseEinstein.HardSphereForwardSecants

/-!
# Bulk free-energy secants for removing a macroscopic span
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

theorem eventually_floor_span_le_particleCount {d t : ℝ} (ht : 0 ≤ t) (hdt : t < d) :
    ∀ᶠ b in thermodynamic d, ⌊t * b.volume⌋₊ ≤ b.particles := by
  have h := (tendsto_density_thermodynamic d).sub (tendsto_floor_span d t ht)
  filter_upwards [(tendsto_order.1 h).1 0 (sub_pos.mpr hdt)] with b hb
  have hLe : (⌊t * b.volume⌋₊ : ℝ) < b.particles :=
    (div_lt_div_iff_of_pos_right b.volume_pos).mp (sub_pos.mp hb)
  exact Nat.cast_le.mp hLe.le

theorem eventually_hardSphere_partitionFunction_pos_through_sub_floor
    (a : {a : ℝ // 0 < a}) (T : Temperature) {d D t : ℝ} (ht : 0 ≤ t) (hdt : t < d)
    (hdD : d < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∀ᶠ b in thermodynamic d,
      let k := ⌊t * b.volume⌋₊
      k ≤ b.particles ∧ ∀ i ≤ k,
        0 < interactionPartitionFunction (b.withParticles (b.particles - k + i)) (.hardSphere a) T := by
  filter_upwards [eventually_floor_span_le_particleCount ht hdt,
    (tendsto_order.1 (tendsto_density_thermodynamic d)).2 D hdD,
    (tendsto_atTop.1 (tendsto_side_thermodynamic d)) (20 * a.val)] with b hK hN hL
  intro k
  refine ⟨hK, fun i hi ↦ ?_⟩
  apply hardSpherePartitionFunction_pos_of_dilute_density (b.withParticles (b.particles - k + i)) a T hDilute hL
  change (↑(b.particles - k + i) : ℝ) ≤ D * b.volume
  have hi' : b.particles - k + i ≤ b.particles := by omega
  exact (Nat.cast_le.mpr hi').trans ((div_le_iff₀ b.volume_pos).mp hN.le)

set_option maxHeartbeats 1500000 in
/-- The relative logarithmic cost per particle of removing a fixed
density increment converges to the left bulk secant with the Gibbs sign. -/
theorem tendsto_hardSphere_log_partitionRatio_sub_floor
    (a : {a : ℝ // 0 < a}) (T : Temperature) {d D t : ℝ}
    (ht : 0 < t) (hdt : t < d) (hdD : d < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    {f : ℝ → ℝ} (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    Tendsto (fun b : Box ↦
      let k := ⌊t * b.volume⌋₊
      Real.log (interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T /
        interactionPartitionFunction b (.hardSphere a) T) / (k : ℝ))
      (thermodynamic d) (𝓝 (slope f d (d - t) / T.val)) := by
  let k (b : Box) := ⌊t * b.volume⌋₊
  let span (b : Box) := (k b : ℝ) / b.volume
  let B (b : Box) := b.withParticles (b.particles - k b)
  let L (b : Box) := canonicalFreeEnergy b (.hardSphere a) T / b.volume
  let R (b : Box) := canonicalFreeEnergy (B b) (.hardSphere a) T / b.volume
  have hs : Tendsto span (thermodynamic d) (𝓝 t) := tendsto_floor_span d t ht.le
  have hB : Tendsto B (thermodynamic d) (thermodynamic (d - t)) := by
    apply tendsto_box_withParticles_of_density
    apply ((tendsto_density_thermodynamic d).sub hs).congr'
    filter_upwards [eventually_floor_span_le_particleCount ht.le hdt] with b hb
    change b.density - (k b : ℝ) / b.volume = ((b.particles - k b : ℕ) : ℝ) / b.volume
    rw [Nat.cast_sub hb, sub_div, Box.density]
  have hL : Tendsto L (thermodynamic d) (𝓝 (f d)) := hLim d ⟨ht.trans hdt, hdD⟩
  have hR : Tendsto R (thermodynamic d) (𝓝 (f (d - t))) :=
    (hLim (d - t) ⟨sub_pos.mpr hdt, (sub_lt_self d ht).trans hdD⟩).comp hB
  have h := (((hL.sub hR).div hs ht.ne').div tendsto_const_nhds T.property.ne')
  have hEq : ((f d - f (d - t)) / t) / T.val = slope f d (d - t) / T.val := by
    rw [slope_def_field, show d - t - d = -t by ring, div_neg, ← neg_div, neg_sub]
  rw [hEq] at h
  apply h.congr'
  filter_upwards [eventually_hardSphere_partitionFunction_pos_through_sub_floor a T ht.le hdt hdD hDilute,
    (tendsto_order.1 hs).1 0 ht] with b hb hsb
  have hk : k b ≤ b.particles := hb.1
  have hKb : 0 < k b := Nat.cast_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ b.volume_pos).mp hsb)
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  have hLZ : 0 < interactionPartitionFunction b (.hardSphere a) T := by
    have h0 : 0 < interactionPartitionFunction (b.withParticles (b.particles - k b + k b)) (.hardSphere a) T :=
      hb.2 (k b) le_rfl
    rwa [Nat.sub_add_cancel hk, hSelf] at h0
  have hRZ : 0 < interactionPartitionFunction (B b) (.hardSphere a) T := by
    simpa only [Nat.add_zero] using hb.2 0 (Nat.zero_le _)
  change (L b - R b) / span b / T.val =
    Real.log (interactionPartitionFunction (B b) (.hardSphere a) T /
      interactionPartitionFunction b (.hardSphere a) T) / (k b : ℝ)
  rw [Real.log_div hRZ.ne' hLZ.ne']
  dsimp only [L, R, span, canonicalFreeEnergy]
  field_simp [b.volume_pos.ne', T.property.ne', (Nat.cast_pos.mpr hKb : 0 < (k b : ℝ)).ne']
  ring

end
end BoseEinstein
