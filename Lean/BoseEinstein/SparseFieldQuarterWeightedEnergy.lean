import BoseEinstein.SparseFieldHardSphereQuarterTranslateCap

/-! The uniform weighted energy bound for the quarter field on balanced lists. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped Topology

noncomputable section

/-- Every repulsively tilted sector has a weighted excess bounded by the
exact volume of the quarter-cell field and the scalar entropy cost. -/
theorem staticFieldSectorWeight_mul_excess_le_quarterField
    (b : Box) (v : Interaction) (T : Temperature) {n : ℕ} (hn : 0 < n)
    (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ j : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T) (j : Fin (b.particles + 1)) :
    let w := sparseProbeQuarterField b.side S ε
    let q := staticFieldSectorWeight b v T w (-1) μ
    let E := staticFieldSectorExcess b v T w (-1) μ
    0 ≤ q j * E j ∧ q j * E j ≤
      ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 + T.val * Real.exp (-1) := by
  intro w q E
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hw₀ := sparseProbeQuarterField_nonneg b.side S hε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (hw₀ x)).trans_le (sparseProbeQuarterField_le b.side S hε x)
  have hZj := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  have hq := staticFieldSectorWeight_pos_le_one b v T hw hwAbs (-1) μ j hZ hZj
  have hE := staticFieldSectorExcess_nonneg b v T hw hwAbs (-1) μ j hZj (hSupport j)
  refine ⟨mul_nonneg hq.1.le hE,
    (staticFieldSectorWeight_mul_excess_le_density b v T hw hwAbs zero_le_one hw₀ μ j hZ hSupport).trans_eq ?_⟩
  rw [one_mul, show (∫ x, w x) = _ from sparseProbeQuarterField_integral b.side hn S ε]
  ring

private theorem quarterField_scaledCost_le (b : Box) {n : ℕ}
    (S : Finset (Child n)) {ε K h ν D C : ℝ} (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hK : 0 < K) (hh : 0 < h) (hr : 0 < torusMeshWidth b.side n)
    (hDensity : b.density ≤ D)
    (hCard : (S.card : ℝ) ≤ h * C * (K / torusMeshWidth b.side n) ^ ν) :
    ε * b.density * (S.card : ℝ) * torusMeshWidth b.side n / 64 / (h * K) ≤
      (ε * D * C / 64) * (torusMeshWidth b.side n / K) ^ (1 - ν) := by
  let r := torusMeshWidth b.side n
  change 0 < r at hr
  have hp : 0 < h * K := mul_pos hh hK
  apply (div_le_iff₀ hp).2
  have hPow : (r / K) ^ (1 - ν) = (r / K) * (K / r) ^ ν := by
    rw [Real.rpow_sub (div_pos hr hK), Real.rpow_one, Real.div_rpow hr.le hK.le, Real.div_rpow hK.le hr.le]
    field_simp [(Real.rpow_pos_of_pos hr ν).ne', (Real.rpow_pos_of_pos hK ν).ne']
  calc
    _ ≤ ε * D * (S.card : ℝ) * r / 64 := by
      gcongr
    _ ≤ ε * D * (h * C * (K / r) ^ ν) * r / 64 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (mul_nonneg hε hD)) hr.le) (by norm_num)
    _ = _ := by
      rw [hPow]
      field_simp [hK.ne']

set_option maxHeartbeats 1900000 in
/-- On balanced lists the weighted excess divided by the number of coarse cubes
and the healing length tends to zero uniformly over every actual sector. -/
theorem eventually_uniform_weightedQuarterField_excess_le_coarseEnergy
    {ι : Type*} {F : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (n : ι → ℕ) (S : ∀ i, Finset (Child (n i))) (K h μ : ι → ℝ)
    {ε ν D C : ℝ} (hε : 0 ≤ ε) (hν : ν < 1) (hD : 0 ≤ D)
    (hK : Tendsto K F atTop) (hr : Tendsto (fun i ↦ torusMeshWidth (b i).side (n i) / K i) F (𝓝 0))
    (hFields : ∀ᶠ i in F, 0 < n i ∧ 1 ≤ h i ∧ (T i).val ≤ 1 ∧ (b i).density ≤ D ∧
      ((S i).card : ℝ) ≤ h i * C * (K i / torusMeshWidth (b i).side (n i)) ^ ν ∧
      0 < interactionPartitionFunction (b i) (v i) (T i) ∧
      ∀ j : Fin ((b i).particles + 1),
        canonicalFreeEnergy (b i) (v i) (T i) - μ i * (((b i).particles : ℝ) - j.val) ≤
          canonicalFreeEnergy ((b i).withParticles j) (v i) (T i)) :
    ∀ δ > (0 : ℝ), ∀ᶠ i in F, ∀ j : Fin ((b i).particles + 1),
      let w := sparseProbeQuarterField (b i).side (S i) ε
      let q := staticFieldSectorWeight (b i) (v i) (T i) w (-1) (μ i)
      let E := staticFieldSectorExcess (b i) (v i) (T i) w (-1) (μ i)
      q j * E j ≤ δ * (h i * K i) := by
  let R (i : ι) := torusMeshWidth (b i).side (n i)
  let A := ε * D * C / 64
  have hRpow : Tendsto (fun i ↦ A * (R i / K i) ^ (1 - ν)) F (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 - ν)
      (Or.inr (sub_nonneg.mpr hν.le))).tendsto.comp hr).const_mul A
    simpa only [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hν)), mul_zero, Function.comp_def] using h
  have hInv : Tendsto (fun i ↦ Real.exp (-1) / K i) F (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hK).const_mul (Real.exp (-1))
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using h
  have hTotal : Tendsto (fun i ↦ A * (R i / K i) ^ (1 - ν) + Real.exp (-1) / K i) F (𝓝 0) := by
    simpa only [zero_add] using hRpow.add hInv
  intro δ hδ
  filter_upwards [hFields, hK.eventually_gt_atTop (0 : ℝ), hTotal (gt_mem_nhds hδ)] with i hF hKi hDelta
  obtain ⟨hn, hh, hT, hDensity, hCard, hZ, hSupport⟩ := hF
  intro j w q E
  have hi : 0 < h i := zero_lt_one.trans_le hh
  have hR : 0 < R i := div_pos (b i).side.property (Nat.cast_pos.mpr hn)
  have hp := mul_pos hi hKi
  have hE := (staticFieldSectorWeight_mul_excess_le_quarterField (b i) (v i) (T i) hn
    (S i) hε (μ i) hZ hSupport j).2
  have hField := quarterField_scaledCost_le (b i) (S i) hε hD hKi hi hR hDensity hCard
  have hTemp : (T i).val * Real.exp (-1) / (h i * K i) ≤ Real.exp (-1) / K i := by
    refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.exp_nonneg _) hT) hp.le).trans ?_
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hKi
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hKi.le)
  apply (div_le_iff₀ hp).1
  calc
    q j * E j / (h i * K i) ≤
        ε * (b i).density * ((S i).card : ℝ) * R i / 64 / (h i * K i) +
          (T i).val * Real.exp (-1) / (h i * K i) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hE hp.le
    _ ≤ A * (R i / K i) ^ (1 - ν) + Real.exp (-1) / K i := add_le_add hField hTemp
    _ ≤ δ := hDelta.le

end
end BoseEinstein
