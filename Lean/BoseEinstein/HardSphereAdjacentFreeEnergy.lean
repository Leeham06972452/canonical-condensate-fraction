import BoseEinstein.HardSphereOneParticleComparison

/-!
# The hard-sphere adjacent free-energy limit
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem tendsto_hardSphere_oneParticleRemoval (d : ℝ) (hd : 0 < d) :
    Tendsto (fun b : Box ↦ b.withParticles (b.particles - 1)) (thermodynamic d) (thermodynamic d) := by
  have hV : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  have hi := tendsto_inv_atTop_zero.comp hV
  apply tendsto_box_withParticles_of_density
  have h := (tendsto_density_thermodynamic d).sub hi
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_particles_pos hd] with b hb
  rw [Nat.cast_sub (show 1 ≤ b.particles from hb), Nat.cast_one, sub_div, one_div, Box.density, Function.comp_apply]

set_option maxHeartbeats 2200000 in
private theorem tendsto_hardSphere_log_partitionRatio_pred
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    Tendsto (fun b : Box ↦ Real.log (interactionPartitionFunction b (.hardSphere a) T /
        interactionPartitionFunction (b.withParticles (b.particles - 1)) (.hardSphere a) T))
      (thermodynamic d) (𝓝 (-(deriv f d) / T.val)) := by
  let x := -(deriv f d) / T.val
  let prev (b : Box) := b.withParticles (b.particles - 1)
  let Z (b : Box) := interactionPartitionFunction b (.hardSphere a) T
  let A (b : Box) := Real.log (Z b / Z (prev b))
  have hShift : Tendsto prev (thermodynamic d) (thermodynamic d) := tendsto_hardSphere_oneParticleRemoval d hd.1
  have hZ : ∀ᶠ b in thermodynamic d, 0 < Z b := eventually_hardSphere_partitionFunction_pos_at_density a T hd.2 hDilute
  have hZP : ∀ᶠ b in thermodynamic d, 0 < Z (prev b) := hShift.eventually hZ
  have hV : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  change Tendsto A (thermodynamic d) (𝓝 x)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  let θ := 1 - Real.exp (-η)
  have hθ : 0 < θ := by
    have h : Real.exp (-η) < Real.exp 0 := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hη)
    rw [Real.exp_zero] at h
    exact sub_pos.mpr h
  have hθ₁ : θ < 1 := sub_lt_self _ (Real.exp_pos _)
  have hlθ : Real.log (1 - θ) = -η := by
    rw [show 1 - θ = Real.exp (-η) by dsimp only [θ]; ring, Real.log_exp]
  obtain ⟨C, _, hBounds⟩ := eventually_hardSphere_adjacent_logRatio_bounds a T hd hDilute hη hθ hθ₁ hf hLim
  have hInv : Tendsto (fun b : Box ↦ C / b.volume) (thermodynamic d) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hV).const_mul C
  filter_upwards [hBounds, hShift.eventually hBounds, eventually_particles_pos hd.1,
    hZ, hZP, (tendsto_order.1 hInv).2 η hη] with b hb hp hn hz hpz hErr
  have hSelf (c : Box) : c.withParticles c.particles = c := by cases c; rfl
  have hPlus : (prev b).withParticles ((prev b).particles + 1) = b := by
    change b.withParticles (b.particles - 1 + 1) = b
    rw [Nat.sub_add_cancel (show 1 ≤ b.particles from hn), hSelf b]
  have hUpper : Real.log (1 - θ) - (x + η) - C / b.volume ≤ -A b := by
    have h := hb.2
    change Real.log (1 - θ) - (x + η) - C / b.volume ≤ Real.log (Z (prev b) / Z (b.withParticles b.particles)) at h
    rw [hSelf b] at h
    have hLog : Real.log (Z (prev b) / Z b) = -A b := by
      dsimp only [A]
      rw [Real.log_div hpz.ne' hz.ne', Real.log_div hz.ne' hpz.ne']
      ring
    rwa [hLog] at h
  have hLower : Real.log (1 - θ) + (x - η) - C / b.volume ≤ A b := by
    have h := hp.1
    change Real.log (1 - θ) + (x - η) - C / b.volume ≤
      Real.log (Z ((prev b).withParticles ((prev b).particles + 1)) /
        Z ((prev b).withParticles (prev b).particles)) at h
    rw [hPlus, hSelf (prev b)] at h
    exact h
  rw [hlθ] at hUpper hLower
  rw [Real.dist_eq]
  apply abs_lt.mpr
  dsimp only [η] at hUpper hLower hErr
  exact ⟨by linarith, by linarith⟩

/-- A convex bulk thermodynamic limit implies differentiability and the
physical adjacent free-energy limit for hard spheres. -/
theorem thermodynamic_hardSphere_adjacentFreeEnergy_of_limit
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    HasDerivAt f (deriv f d) d ∧ Tendsto
      (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T -
        canonicalFreeEnergy (b.withParticles (b.particles - 1)) (.hardSphere a) T)
      (thermodynamic d) (𝓝 (deriv f d)) := by
  refine ⟨hasDerivAt_hardSphere_bulkFreeEnergy_of_limit a T hd hDilute hf hLim, ?_⟩
  have h := (tendsto_hardSphere_log_partitionRatio_pred a T hd hDilute hf hLim).const_mul (-T.val)
  have hScale : -T.val * (-(deriv f d) / T.val) = deriv f d := by
    field_simp [T.property.ne']
  rw [hScale] at h
  have hZ := eventually_hardSphere_partitionFunction_pos_at_density a T hd.2 hDilute
  have hp := (tendsto_hardSphere_oneParticleRemoval d hd.1).eventually hZ
  apply h.congr'
  filter_upwards [hZ, hp] with b hb hp
  rw [Real.log_div hb.ne' hp.ne']
  unfold canonicalFreeEnergy
  ring

end
end BoseEinstein
