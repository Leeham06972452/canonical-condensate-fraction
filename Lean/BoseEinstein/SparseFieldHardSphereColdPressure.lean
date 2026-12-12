import BoseEinstein.SparseFieldColdSmoothingUniform
import BoseEinstein.SparseThinPressureMesh

/-! Attractive pressure at the hard-sphere cold dyadic scales. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
/-- The physical coarse occupancy estimate gives the hard-sphere
thin attractive pressure bound in the cold regime. The smoothing input
is derived from the actual tilted state at the dyadic healing clock. -/
theorem exists_hardSphereColdStaticFieldMaxSectorRatio_sparseEnvelope_log_le
    {growth : ℝ≥0∞} (hGrowth : growth ≠ ∞) {ν M D O : ℝ}
    (hν : ν < 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hO : 0 ≤ O) :
    ∃ gain > (0 : ℝ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (b : Box) (v : {a : ℝ // 0 < a}) (T : Temperature)
        (_hSectors : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere v) T)
        {m : ℕ} [NeZero m] {r K u ε : ℝ},
        1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val → 0 < r → r ≤ K →
        K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 4 * K →
        0 < u → u * K ^ 2 = 1 → 0 ≤ ε → ε ≤ gain → ∀ μ : ℝ, μ ≤ M / K ^ 2 →
        ∀ {ι : Type*} [Fintype ι] (z : ι → Torus b.side), SparseTorusGrowth b.side z r K growth ν →
        ∀ overlap : ℕ, growth * ENNReal.ofReal ((torusMeshWidth b.side m / r) ^ ν) ≤ (overlap : ℝ≥0∞) →
        (overlap : ℝ) ≤ O * (K / r) ^ ν → T.val * Real.exp (-1) ≤ (Fintype.card ι : ℝ) * r →
        (∀ j : Fin (b.particles + 1),
          canonicalFreeEnergy b (.hardSphere v) T - μ * ((b.particles : ℝ) - j.val) ≤
            canonicalFreeEnergy (b.withParticles j) (.hardSphere v) T) →
        let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
        let q := staticFieldSectorWeight b (.hardSphere v) T f 1 μ
        let E := staticFieldSectorExcess b (.hardSphere v) T f 1 μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.hardSphere v) T f 1 x
        (∀ (j : Fin (b.particles + 1)) (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card ι →
          (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ρ j y) ≤
            (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
              ENNReal.ofReal (D * (q j * E j / u))) →
          T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere v) T f 1 μ) ≤
            ε / r ^ 2 * (4 * A * (Fintype.card ι : ℝ) * r ^ 3) := by
  obtain ⟨a, ha, B, G, hB, hG, hSmooth⟩ :=
    exists_hardSphereColdSparseGaussianBound hGrowth hν hM
  obtain ⟨A, hA, hPressure⟩ := exists_staticFieldMaxSectorRatio_sparseEnvelope_log_le (κ := 8)
    (by norm_num) hB hG hD hO
  let c := (1 / 2 : ℝ) / (A + 1)
  let gain := min a c
  have hc : 0 < c := div_pos (by norm_num) (by positivity)
  refine ⟨gain, lt_min ha hc, A, hA, ?_⟩
  intro b v T hSectors m hm r K u ε hK hLong hSide hr hrK hKwidth hWidth hu huK hε hGain μ hμ ι _ z
    hList overlap hOverlap hOverlap' hTemp hSupport f q E ρ hCoarse
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hεa : ε ≤ a := hGain.trans (min_le_left _ _)
  have hεc : ε ≤ c := hGain.trans (min_le_right _ _)
  have hZ : 0 < interactionPartitionFunction b (.hardSphere v) T := by
    have hSame : b.withParticles b.particles = b := by cases b; rfl
    simpa only [hSame] using hSectors b.particles le_rfl
  have hCont : Continuous (sparseTorusEnvelopeReal b.side r z) := by
    unfold sparseTorusEnvelopeReal
    apply continuous_finsetSum _
    intro i _
    simp_rw [torusDistance_comm b.side (z i)]
    exact Real.continuous_exp.comp ((continuous_torusDistance_right b.side (z i)).neg.div_const r)
  have hf : Continuous f := hCont.const_mul _
  have hf₀ (x : Torus b.side) : 0 ≤ f x := by
    unfold f sparseTorusEnvelopeReal
    exact mul_nonneg (div_nonneg hε (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  obtain ⟨t, htLo, htHi, htSmooth⟩ :=
    hSmooth b v T hSectors z hK hLong hr hrK hSide hε hεa hμ hList hf.measurable
      (Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ (fun _ ↦ le_rfl)
  have ht : 0 < t := (div_pos (sq_pos_of_pos hK₀) (by norm_num : (0 : ℝ) < 4)).trans_le htLo
  have htSide : t ≤ b.side.val ^ 2 := htHi.trans (pow_le_pow_left₀ hK₀.le (by linarith only [hSide, hK]) 2)
  have hSqrtLo : K / 2 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [htLo, show (K / 2) ^ 2 = K ^ 2 / 4 by ring])
  have hSqrtHi : Real.sqrt t ≤ K := (Real.sqrt_le_sqrt htHi).trans_eq (Real.sqrt_sq hK₀.le)
  have htSqrtLo : torusMeshWidth b.side m / 8 ≤ Real.sqrt t := by linarith only [hWidth, hSqrtLo]
  have htSqrtHi : Real.sqrt t ≤ 8 * torusMeshWidth b.side m := by
    linarith only [hSqrtHi, hKwidth, hK]
  have hSmall : A * ε * (r / K) ^ (1 - ν) ≤ 1 / 2 := by
    have hPow : (r / K) ^ (1 - ν) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hr.le hK₀.le) ((div_le_one₀ hK₀).mpr hrK)
        (sub_nonneg.mpr hν.le)
    have h := (mul_le_of_le_one_right (mul_nonneg hA hε) hPow).trans
      (mul_le_mul_of_nonneg_left hεc hA)
    refine h.trans ?_
    dsimp only [c]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < A + 1)]
    linarith
  exact hPressure b (.hardSphere v) T hZ
    ht htSide htSqrtLo htSqrtHi hr hrK hKwidth hWidth (by linarith only [hrK, hSide, hK]) hu huK hν.le hε
    z hList overlap hOverlap hOverlap' hTemp hSmall μ (fun j _ ↦ hSupport j) htSmooth hCoarse

end
end BoseEinstein
