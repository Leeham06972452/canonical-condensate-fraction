import BoseEinstein.HardSphereVacancyBand

/-!
# The two one-step logarithmic partition comparisons
-/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem log_ratio_ge_of_exp_mul_le {R c E : ℝ} (hc : 0 < c)
    (h : Real.exp E * c ≤ R) : E + Real.log c ≤ Real.log R := by
  have hm := Real.log_le_log (mul_pos (Real.exp_pos E) hc) h
  rwa [Real.log_mul (Real.exp_pos E).ne' hc.ne', Real.log_exp] at hm

set_option maxHeartbeats 2350000 in
/-- The gain band yields both one-particle ratios. The finite-volume
error comes from the one-step binomial weights. -/
theorem eventually_hardSphere_adjacent_logRatio_bounds
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d η θ : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    (hη : 0 < η) (hθ : 0 < θ) (hθ₁ : θ < 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    let x := -(deriv f d) / T.val
    ∃ C > 0, ∀ᶠ b : Box in thermodynamic d,
      let Z (n : ℕ) := interactionPartitionFunction (b.withParticles n) (.hardSphere a) T
      let n := b.particles
      Real.log (1 - θ) + (x - η) - C / b.volume ≤ Real.log (Z (n + 1) / Z n) ∧
      Real.log (1 - θ) - (x + η) - C / b.volume ≤ Real.log (Z (n - 1) / Z n) := by
  intro x
  have hDeriv := hasDerivAt_hardSphere_bulkFreeEnergy_of_limit a T hd hDilute hf hLim
  have hL : derivWithin f (Iio d) d = deriv f d :=
    hDeriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio d)
  have hR : derivWithin f (Ioi d) d = deriv f d :=
    hDeriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi d)
  obtain ⟨γ, hγ, hBand⟩ := eventually_hardSphere_vacancyLogGain_band_mass a T hd hDilute hη hθ hf hLim
  dsimp only at hBand
  rw [hL, hR] at hBand
  let C := 6 / γ
  have hC : 0 < C := div_pos (by norm_num) hγ
  refine ⟨C, hC, ?_⟩
  have hVol : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  have hD : Tendsto (fun b : Box ↦ ((b.particles + 1 : ℕ) : ℝ) / b.volume) (thermodynamic d) (𝓝 d) := by
    have h := (tendsto_density_thermodynamic d).add (tendsto_inv_atTop_zero.comp hVol)
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, Box.density, add_zero, Function.comp_def] using h
  obtain ⟨w₀, _, hw₀, _, hW⟩ := exists_uniform_confinedVacancyWeight_bounds a T
  filter_upwards [hBand, (tendsto_atTop.1 hVol) (2 / γ), eventually_particles_pos hd.1,
    (tendsto_order.1 hD).2 D hd.2,
    (tendsto_atTop.1 (tendsto_side_thermodynamic d)) (max 1 (20 * a.val))] with b hb hV hn hDens hBox
  intro Z n
  obtain ⟨g, hg, hlo, _, hMass⟩ := hb
  let I := Fin 3 → Fin g
  let z : I → Torus b.side := torusMeshCenter b.side
  let w := confinedVacancyWeight b a T
  let e := γ * b.volume
  let μ := canonicalLoopMeasure b (.hardSphere a) T
  let Q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z
  let X (p : CanonicalLoopSample b) := vacancyLogGain w (Q p)
  let E := {p | e ≤ ((Q p).1 : ℝ) ∧ e ≤ ((Q p).2 : ℝ) ∧ x - η < X p ∧ X p < x + η}
  let U := {p | e ≤ ((Q p).1 : ℝ) ∧ e ≤ ((Q p).2 : ℝ) ∧ x - η ≤ X p}
  let V := {p | e ≤ ((Q p).1 : ℝ) ∧ e ≤ ((Q p).2 : ℝ) ∧ X p ≤ x + η}
  have hE : 1 - θ ≤ μ.real E := hMass
  have hN : (1 : ℕ) ≤ n := hn
  have hSite (c c' : I) (hcc' : c ≠ c') :
      10 * a.val ≤ torusDistance b.side (z c) (z c') :=
    hlo.trans (torusMeshWidth_le_dist_centers b.side hg hcc')
  have hSize₁ : 1 ≤ b.side.val := (le_max_left _ _).trans hBox
  have hSize₂ : 20 * a.val ≤ b.side.val := (le_max_right _ _).trans hBox
  have hw : 0 < w := hw₀.trans_le (hW b hSize₁ hSize₂).1
  have he : 0 < e := mul_pos hγ b.volume_pos
  have hFit : (2 : ℝ) * (↑(1 : ℕ) : ℝ) ≤ e := by
    norm_num only [Nat.cast_one, mul_one]
    exact ((div_le_iff₀ hγ).mp hV).trans_eq (mul_comm _ _)
  have hZ (j : ℕ) (hj : j ≤ n + 1) : 0 < Z j :=
    hardSpherePartitionFunction_pos_of_dilute_density (b.withParticles j) a T hDilute hSize₂
      ((Nat.cast_le.mpr hj).trans ((div_le_iff₀ b.volume_pos).mp hDens.le))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T (hZ n (Nat.le_succ _))
  have hU : 1 - θ ≤ μ.real U := hE.trans (measureReal_mono (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1.le⟩))
  have hV' : 1 - θ ≤ μ.real V := hE.trans (measureReal_mono (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.2.le⟩))
  let err := (3 / e) * ((↑(1 : ℕ) : ℝ) ^ 2 + ↑(1 : ℕ))
  have hP : Real.exp ((↑(1 : ℕ) : ℝ) * (x - η) - err) * μ.real U ≤ Z (n + 1) / Z n :=
    hardSphere_vacancyLogGain_upper_tail_insert_le b a T n 1 z hSite hw
      (fun i hi ↦ hZ (n + i) (Nat.add_le_add_left hi _)) he hFit (x - η)
  have hM : Real.exp (-(↑(1 : ℕ) : ℝ) * (x + η) - err) * μ.real V ≤ Z (n - 1) / Z n :=
    hardSphere_vacancyLogGain_lower_tail_delete_le b a T n 1 z hSite hw hN
      (fun i hi ↦ hZ (n - 1 + i) (by omega)) he hFit (x + η)
  have hErr : err = C / b.volume := by
    dsimp only [err, e, C]
    simp only [Nat.cast_one, one_pow, div_div]
    ring
  have hP' : Real.exp ((x - η) - C / b.volume) * μ.real U ≤ Z (n + 1) / Z n := by
    simpa only [hErr, Nat.cast_one, one_mul] using hP
  have hM' : Real.exp (-(x + η) - C / b.volume) * μ.real V ≤ Z (n - 1) / Z n := by
    simpa only [hErr, Nat.cast_one, neg_mul, one_mul] using hM
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hPlus := log_ratio_ge_of_exp_mul_le hθ'
    ((mul_le_mul_of_nonneg_left hU (Real.exp_nonneg _)).trans hP')
  have hMinus := log_ratio_ge_of_exp_mul_le hθ'
    ((mul_le_mul_of_nonneg_left hV' (Real.exp_nonneg _)).trans hM')
  exact ⟨by linarith only [hPlus], by linarith only [hMinus]⟩

end
end BoseEinstein
