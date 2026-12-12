import BoseEinstein.LocalEquilibriumCriticalFreeEnergy

/-! # The vacuum endpoint of the canonical supporting line -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology ENNReal

noncomputable section

/-- Finite-volume comparison with the massive ideal reference in physical units. -/
theorem canonicalSpecificFreeEnergy_ge_massiveIdeal (b : Box) (v : Interaction)
    (T : Temperature) {m : ℝ} (hm : 0 < m)
    (hadm : ∀ a, v = .hardSphere a → (hardSphereDomain b a.val).Nonempty) :
    let β := scaledInverseTemperature 1 T;
    -T.val * (β * m * b.density + massiveIdealLogPartition b.side β m / b.volume) ≤
      canonicalSpecificFreeEnergy b v T := by
  have hScale : scaledBox (show 0 < (1 : ℝ) from zero_lt_one) b = b := by
    cases b
    simp [scaledBox, densityLength]
  have hGap := (canonicalMeasuredKL_le_freeEnergy_gap b v T (ρ := 1) zero_lt_one hm hadm).2
  have hLog := sub_nonneg.1 (ENNReal.toReal_nonneg.trans hGap)
  rw [hScale] at hLog
  have hDiv := div_le_div_of_nonneg_right hLog b.volume_pos.le
  rw [add_div, mul_div_assoc] at hDiv
  simpa only [canonicalSpecificFreeEnergy, canonicalFreeEnergy, Box.density, mul_div_assoc]
    using mul_le_mul_of_nonpos_left hDiv (neg_nonpos.2 T.property.le)

private theorem massiveIdealContinuumLogPressure_le_exp_mul {β m : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) :
    massiveIdealContinuumLogPressure β m ≤ Real.exp (-(β * m)) * idealContinuumLogPressure β := by
  rw [(massiveIdealContinuumLogPressure_series hβ hm).2, idealContinuumLogPressure,
    zetaFiveHalves, mul_left_comm (Real.exp _)]
  let w (n : ℕ) := ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))
  have hw : Summable w := by
    simpa only [w, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : -(5 / 2 : ℝ) < -1))
  have hw₀ (n : ℕ) : 0 ≤ w n := by
    dsimp only [w]
    positivity
  have hPoint (n : ℕ) : Real.exp (-((n : ℝ) + 1) * (β * m)) * w n ≤
      Real.exp (-(β * m)) * w n := by
    apply mul_le_mul_of_nonneg_right _ (hw₀ n)
    apply Real.exp_le_exp.mpr
    have hOne : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h := mul_le_mul_of_nonneg_right hOne (mul_nonneg hβ.le hm)
    linarith only [h]
  have hs : Summable (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * (β * m)) * w n) :=
    (hw.mul_left _).of_nonneg_of_le (fun n ↦ mul_nonneg (Real.exp_nonneg _) (hw₀ n)) hPoint
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hβ.le _)
  rw [← hw.tsum_mul_left]
  exact hs.tsum_le_tsum hPoint (hw.mul_left _)

/-- The canonical free energy per volume vanishes along every thermodynamic
approach to zero density. The particle number may grow as the density vanishes. -/
theorem tendsto_canonicalSpecificFreeEnergy_at_vacuum (v : Interaction) (T : Temperature) :
    Tendsto (fun b ↦ canonicalSpecificFreeEnergy b v T) (thermodynamic 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let β := scaledInverseTemperature 1 T
    have hβ : 0 < β := scaledInverseTemperature_pos zero_lt_one T
    have hExponent : Tendsto (fun m : ℝ ↦ -(β * m)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ)
    have hDecay : Tendsto (fun m : ℝ ↦ T.val * (Real.exp (-(β * m)) * idealContinuumLogPressure β))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, mul_zero] using
        ((Real.tendsto_exp_atBot.comp hExponent).mul_const (idealContinuumLogPressure β)).const_mul T.val
    obtain ⟨m, hm, hSmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_order.1 hDecay).2 (-x) (neg_pos.2 hx))).exists
    have hAdmissible : ∀ᶠ b in thermodynamic 0,
        ∀ a, v = .hardSphere a → (hardSphereDomain b a.val).Nonempty := by
      cases v with
      | bounded w => exact Eventually.of_forall (fun b a h ↦ by cases h)
      | hardSphere a =>
        have ha : 0 < ((4 * a.val) ^ 3)⁻¹ := inv_pos.2 (pow_pos (mul_pos (by norm_num) a.property) 3)
        exact (eventually_hardSphereDomain_nonempty a.property ha).mono fun b hb a' h ↦
          (Interaction.hardSphere.inj h) ▸ hb
    have hReference : Tendsto
        (fun b : Box ↦ -T.val * (β * m * b.density + massiveIdealLogPartition b.side β m / b.volume))
        (thermodynamic 0) (𝓝 (-T.val * massiveIdealContinuumLogPressure β m)) := by
      simpa only [mul_zero, zero_add] using (((tendsto_density_thermodynamic 0).const_mul (β * m)).add
        (tendsto_massiveIdealLogPartition_per_volume 0 hβ hm)).const_mul (-T.val)
    have hLower : x < -T.val * massiveIdealContinuumLogPressure β m := by
      have h := mul_le_mul_of_nonneg_left (massiveIdealContinuumLogPressure_le_exp_mul hβ hm.le) T.property.le
      linarith only [h, hSmall]
    filter_upwards [(tendsto_order.1 hReference).1 _ hLower, hAdmissible] with b hb ha
    exact hb.trans_le (canonicalSpecificFreeEnergy_ge_massiveIdeal b v T hm ha)
  · obtain ⟨C, a, ha, hUpper⟩ := exists_eventually_canonicalSpecificFreeEnergy_le_linear_near_vacuum v T
    have hLine : Tendsto (fun b : Box ↦ C * b.density) (thermodynamic 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_density_thermodynamic 0).const_mul C
    filter_upwards [hUpper 0 ha, (tendsto_order.1 hLine).2 x hx] with b hu hx'
    exact hu.trans_lt hx'

@[simp] theorem canonicalBulkFreeEnergy_zero (v : Interaction) (T : Temperature) :
    canonicalBulkFreeEnergy v T 0 = 0 := by
  let _ := thermodynamic_neBot (ρ := 0) le_rfl
  exact (tendsto_canonicalSpecificFreeEnergy_at_vacuum v T).liminf_eq

private theorem interactionKernel_withParticles_zero (b : Box) (v : Interaction) (t : ℝ)
    (p : LabelledEndpoints (b.withParticles 0)) :
    interactionKernel (b.withParticles 0) v t p = 1 := by
  let B := b.withParticles 0
  let _ : IsEmpty (Direction B) := ⟨fun i ↦ Fin.elim0 i.1⟩
  have hWeight (ω : ConfigurationPath 0 b.side) : interactionPathWeight B v t ω = 1 := by
    cases v with
    | bounded w =>
      simp [interactionPathWeight, softPathWeight, Interaction.pairEnergy, B, Box.withParticles]
    | hardSphere a =>
      classical
      change (staysAllowed 0 b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1
      apply indicator_of_mem _ (fun _ ↦ (1 : ℝ≥0∞))
      intro X _ i
      exact i.elim0
  change (bridgeEndpointKernel B t (interactionPathWeight B v t) p).toReal = 1
  have hDensity (z : ConfigurationDisplacement B) : displacementPDF B t z = 1 := by
    simp [displacementPDF]
  have hSum : (∑' _ : Direction B → ℤ, (1 : ℝ≥0∞)) = 1 :=
    tsum_eq_single 0 fun n hn ↦ (hn (funext fun i ↦ isEmptyElim i)).elim
  simp only [bridgeEndpointKernel, hDensity, bridgeWeightAverage, hWeight,
    lintegral_const, measure_univ, mul_one, hSum, ENNReal.toReal_one]

/-- The empty canonical sector has partition function one for either interaction. -/
@[simp] theorem interactionPartitionFunction_withParticles_zero (b : Box) (v : Interaction)
    (T : Temperature) : interactionPartitionFunction (b.withParticles 0) v T = 1 := by
  let B := b.withParticles 0
  have hVol : (volume : Measure (Configuration B)) univ = 1 := by
    simp [configuration_volume_univ, B, Box.withParticles]
  have hEnd : EndpointVolume B univ = 1 := by
    rw [← univ_prod_univ, Measure.prod_prod, hVol, mul_one]
  have hPair (σ : Equiv.Perm (Fin B.particles)) (p : LabelledEndpoints B) :
      permutationLoopPair B v (T.val⁻¹ / 2) σ p = 1 := by
    unfold permutationLoopPair
    rw [interactionKernel_withParticles_zero b v _ p,
      interactionKernel_withParticles_zero b v _ (p.1, relabelConfiguration B σ p.2), mul_one]
  change interactionPartitionFunction B v T = 1
  let _ : Unique (Equiv.Perm (Fin B.particles)) :=
    ⟨⟨Equiv.refl _⟩, fun σ ↦ Equiv.ext (fun i ↦ i.elim0)⟩
  rw [interactionPartitionFunction_eq_symmetrizedCycleTrace, symmetrizedCycleTrace]
  simp only [hPair, integral_const, measureReal_def, hEnd, ENNReal.toReal_one, smul_eq_mul,
    mul_one, Fintype.sum_unique, B, Box.withParticles, Nat.factorial_zero, Nat.cast_one, inv_one]

@[simp] theorem canonicalFreeEnergy_withParticles_zero (b : Box) (v : Interaction)
    (T : Temperature) : canonicalFreeEnergy (b.withParticles 0) v T = 0 := by
  simp [canonicalFreeEnergy]

/-- In a compact density interval below the packing ceiling, the physical
bulk free energy is convex and all thermodynamic limits include the vacuum. -/
theorem canonicalPacking_bulk_limits_on_Icc (v : Interaction) (T : Temperature)
    {D D' : ℝ} (hp : CanonicalPacking v D) (_hD' : 0 < D') (hDD' : D' < D) :
    ConvexOn ℝ (Icc 0 D') (canonicalBulkFreeEnergy v T) ∧
      ∀ d ∈ Icc 0 D', Tendsto (fun b ↦ canonicalSpecificFreeEnergy b v T)
        (thermodynamic d) (𝓝 (canonicalBulkFreeEnergy v T d)) := by
  obtain ⟨hConvex, hLimits⟩ := canonicalPacking_bulk_limits v T hp
  have hEndpoint {y t : ℝ} (hy : y ∈ Icc 0 D') (ht : 0 ≤ t) (ht' : t ≤ 1) :
      canonicalBulkFreeEnergy v T (t * y) ≤ t * canonicalBulkFreeEnergy v T y := by
    rcases hy.1.eq_or_lt with rfl | hy₀
    · simp
    rcases ht.eq_or_lt with rfl | ht₀
    · simp
    rcases ht'.eq_or_lt with rfl | ht₁
    · simp
    have hty : t * y < y := by simpa only [one_mul] using mul_lt_mul_of_pos_right ht₁ hy₀
    have hBound := canonicalBulkFreeEnergy_le_vacuum_interpolation v T hp
      (mul_pos ht₀ hy₀) hty (hy.2.trans_lt hDD')
    rwa [mul_div_cancel_right₀ t hy₀.ne'] at hBound
  constructor
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    change canonicalBulkFreeEnergy v T (a * x + b * y) ≤
      a * canonicalBulkFreeEnergy v T x + b * canonicalBulkFreeEnergy v T y
    rcases hx.1.eq_or_lt with rfl | hx₀
    · simpa only [canonicalBulkFreeEnergy_zero, mul_zero, zero_add] using
        hEndpoint hy hb (show b ≤ 1 by linarith only [hab, ha])
    rcases hy.1.eq_or_lt with rfl | hy₀
    · simpa only [canonicalBulkFreeEnergy_zero, mul_zero, add_zero] using
        hEndpoint hx ha (show a ≤ 1 by linarith only [hab, hb])
    exact hConvex.2 ⟨hx₀, hx.2.trans_lt hDD'⟩ ⟨hy₀, hy.2.trans_lt hDD'⟩ ha hb hab
  · intro d hd
    rcases hd.1.eq_or_lt with rfl | hd₀
    · simpa only [canonicalBulkFreeEnergy_zero] using tendsto_canonicalSpecificFreeEnergy_at_vacuum v T
    exact (hLimits d ⟨hd₀, hd.2.trans_lt hDD'⟩).1

/-- The physical vacuum obeys the sharp lower supporting line, with the
same per-particle tolerance as a nearby canonical sector. -/
theorem eventually_canonicalSupportingLine_at_vacuum (v : Interaction) (T : Temperature)
    {D ε : ℝ} (hp : CanonicalPacking v D) (hD : 1 < D) (hε : 0 < ε) :
    ∀ᶠ b in thermodynamic 1,
      canonicalFreeEnergy b v T - (deriv (canonicalBulkFreeEnergy v T) 1 + ε) * b.particles ≤
        canonicalFreeEnergy (b.withParticles 0) v T := by
  let f := canonicalBulkFreeEnergy v T
  obtain ⟨hConv, hLim⟩ := canonicalPacking_bulk_limits_on_Icc v T hp zero_lt_one hD
  have hOne : (1 : ℝ) ∈ Ioo 0 D := ⟨zero_lt_one, hD⟩
  have hDeriv := ((canonicalPacking_bulk_limits v T hp).2 1 hOne).2.1
  have hSlope := hConv.slope_le_deriv (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_lt_one hDeriv.differentiableAt
  rw [slope_def_field, canonicalBulkFreeEnergy_zero, sub_zero, sub_zero, div_one] at hSlope
  have hLine := (hLim 1 ⟨zero_le_one, le_rfl⟩).sub
    ((tendsto_density_thermodynamic 1).const_mul (deriv f 1 + ε))
  have hStrict : f 1 - (deriv f 1 + ε) * 1 < 0 := by
    dsimp only [f]
    linarith only [hSlope, hε]
  filter_upwards [(tendsto_order.1 hLine).2 0 hStrict] with b hb
  rw [canonicalFreeEnergy_withParticles_zero]
  change canonicalFreeEnergy b v T / b.volume -
    (deriv f 1 + ε) * ((b.particles : ℝ) / b.volume) < 0 at hb
  rw [← mul_div_assoc, ← sub_div] at hb
  simpa only [zero_mul] using ((div_lt_iff₀ b.volume_pos).1 hb).le

end
end BoseEinstein
