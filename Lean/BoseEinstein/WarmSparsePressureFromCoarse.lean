import BoseEinstein.ColdNativePressureFromCoarse
import BoseEinstein.WarmSparseWholePeriodSmoothing

/-! The attractive field of a balanced warm witness at a whole-period healing clock. -/

namespace BoseEinstein

open MeasureTheory Filter Set GoodSiteWitness OAI.HardSphere
open scoped ENNReal
open private continuous_sparseTorusEnvelopeReal_cold from BoseEinstein.SparseFieldBoundedColdUniformSmoothing
open private staticFieldMaxSectorRatio_zeroField from BoseEinstein.ColdNativePressureFromCoarse

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
/-- The actual whole-period smoothing converts coarse occupancy into the
thin attractive pressure bound at any positive lower bound on the period. -/
theorem exists_warmStaticFieldMaxSectorRatio_sparseEnvelope_log_le
    {growth : ℝ≥0∞} (hGrowth : growth ≠ ∞) {ν M D O β₀ : ℝ}
    (hν : ν < 1) (_hM : 0 ≤ M) (hD : 0 ≤ D) (hO : 0 ≤ O) (hβ₀ : 0 < β₀) :
    ∃ gain > (0 : ℝ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature)
        (_hSectors : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
        {m : ℕ} [NeZero m] {r K u ε : ℝ},
        1 ≤ K → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val → 0 < r → r ≤ K →
        K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 4 * K →
        0 < u → u * K ^ 2 = 1 → 0 ≤ ε → ε ≤ gain → ∀ μ : ℝ, 0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {ι : Type*} [Fintype ι] (z : ι → Torus b.side), SparseTorusGrowth b.side z r K growth ν →
        ∀ overlap : ℕ, growth * ENNReal.ofReal ((torusMeshWidth b.side m / r) ^ ν) ≤ (overlap : ℝ≥0∞) →
        (overlap : ℝ) ≤ O * (K / r) ^ ν → T.val * Real.exp (-1) ≤ (Fintype.card ι : ℝ) * r →
        (∀ j : Fin (b.particles + 1),
          canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
            canonicalFreeEnergy (b.withParticles j) v T) →
        let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
        let q := staticFieldSectorWeight b v T f 1 μ
        let E := staticFieldSectorExcess b v T f 1 μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 x
        (∀ (j : Fin (b.particles + 1)) (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card ι →
          (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ρ j y) ≤
            (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
              ENNReal.ofReal (D * (q j * E j / u))) →
          T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ) ≤
            ε / r ^ 2 * (4 * A * (Fintype.card ι : ℝ) * r ^ 3) := by
  obtain ⟨a, ha, B, G, hB, hG, hSmooth⟩ :=
    exists_wholePeriodSparseGaussianBound_of_periodLowerBound (M := M) hGrowth hν hβ₀
  obtain ⟨A, hA, hPressure⟩ := exists_staticFieldMaxSectorRatio_sparseEnvelope_log_le (κ := 8)
    (by norm_num) hB hG hD hO
  let c := (1 / 2 : ℝ) / (A + 1)
  let gain := min a c
  have hc : 0 < c := div_pos (by norm_num) (by positivity)
  refine ⟨gain, lt_min ha hc, A, hA, ?_⟩
  intro b v T hSectors m hm r K u ε hK hβ hPeriod hSide hr hrK hKwidth hWidth hu huK hε hGain μ hμ hμK ι _ z
    hList overlap hOverlap hOverlap' hTemp hSupport f q E ρ hCoarse
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hεa : ε ≤ a := hGain.trans (min_le_left _ _)
  have hεc : ε ≤ c := hGain.trans (min_le_right _ _)
  have hZ : 0 < interactionPartitionFunction b v T := by
    have hSame : b.withParticles b.particles = b := by cases b; rfl
    simpa only [hSame] using hSectors b.particles le_rfl
  have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
  have hf₀ (x : Torus b.side) : 0 ≤ f x :=
    mul_nonneg (div_nonneg hε (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  let w (x : Torus b.side) := -f x
  have hw : Measurable w := hf.measurable.neg
  have hwB (x : Torus b.side) : |w x| ≤ (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x := by
    change |(-f x)| ≤ f x
    rw [abs_neg, abs_of_nonneg (hf₀ x)]
  obtain ⟨t, htLo, htHi, htSmooth⟩ :=
    hSmooth b v T hZ z hβ hPeriod hSide hr hrK hε hεa hμ hμK hList w hw hwB
  have hWeight : staticFieldSectorWeight b v T w (-1) μ = q :=
    staticFieldSectorWeight_neg_eq_attractive b v T f μ
  have hDensity (j : Fin (b.particles + 1)) :
      canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) =
        canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 :=
    canonicalStaticFieldCutOneBodyDensity_neg_eq_attractive (b.withParticles j) v T f
  simp only [hWeight, hDensity] at htSmooth
  have htLo' : K ^ 2 / 4 ≤ t := (by nlinarith only [sq_nonneg K] : K ^ 2 / 4 ≤ K ^ 2 / 2).trans htLo
  have ht : 0 < t := (div_pos (sq_pos_of_pos hK₀) (by norm_num : (0 : ℝ) < 4)).trans_le htLo'
  have htSide : t ≤ b.side.val ^ 2 := htHi.trans (pow_le_pow_left₀ hK₀.le (by linarith only [hSide, hK]) 2)
  have hSqrtLo : K / 2 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [htLo', show (K / 2) ^ 2 = K ^ 2 / 4 by ring])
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
  exact hPressure b v T hZ
    ht htSide htSqrtLo htSqrtHi hr hrK hKwidth hWidth (by linarith only [hrK, hSide, hK]) hu huK hν.le hε
    z hList overlap hOverlap hOverlap' hTemp hSmall μ (fun j _ ↦ hSupport j) htSmooth hCoarse


set_option maxHeartbeats 2400000 in
/-- On any native balanced witness, coarse-cell occupation on one healing-scale
mesh suffices for the enlarged-field pressure. The gain and mass constant
are uniform in the fine mesh and the box. -/
theorem exists_warmNativeUpperSparsePressureBound_of_coarse {ζ M D β₀ : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hβ₀ : 0 < β₀) :
    ∃ gain > (0 : ℝ), ∃ massDensity ≥ (0 : ℝ),
      ∀ (b : Box) (v : Interaction) (T : Temperature) {K u μ : ℝ},
      1 ≤ K → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → 4 * K < b.side.val →
      0 < u → u * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) v T) →
      ∀ {m n N : ℕ} (_hm : 0 < m) (_hMesh : m = n * N)
        (V : Finset GoodSiteWitness.Position),
      BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
      ∀ hValid : ∀ w ∈ V, ∀ j, w j < m,
      let S := subperiodWitnessSites V hValid
      let R := torusMeshWidth b.side m
      let r := (Real.pi / 2) * R
      max 1 β₀⁻¹ ≤ R → r ≤ K →
      (∀ (_ : S.Nonempty), ∃ coarse : ℕ, 0 < coarse ∧
        K ≤ torusMeshWidth b.side coarse ∧ torusMeshWidth b.side coarse ≤ 2 * K ∧
        ColdSparseCoarseOccupancy b v T
          (fun x ↦ (gain / r ^ 2) *
            sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x)
          μ u D coarse S.card) →
      coldNativeUpperSparsePressureBound b v T S gain μ massDensity := by
  obtain ⟨gain, hGain, A, hA, hPressure⟩ :=
    exists_warmStaticFieldMaxSectorRatio_sparseEnvelope_log_le
      (growth := 108) (by norm_num) hζ₁ hM hD
      (O := 108 * (2 : ℝ) ^ ζ + 1) (by positivity) hβ₀
  let massDensity := 4 * A * (Real.pi / 2) ^ 3
  refine ⟨gain, hGain, massDensity, by positivity, ?_⟩
  intro b v T K u μ hK hβ hPeriod hSide hu huK hμ hμK hSectors hSupport m n N hm hMesh V hV hValid
    S R r hR hrK hCoarse
  let z (i : S) := torusMeshCenter b.side i.val
  let f (x : Torus b.side) := (gain / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
  change T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ) ≤
    gain / r ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3))
  by_cases hS : S.Nonempty
  · have hπ : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hr₁ : 1 ≤ r := one_le_mul_of_one_le_of_one_le hπ ((le_max_left _ _).trans hR)
    have hr : 0 < r := zero_lt_one.trans_le hr₁
    obtain ⟨coarse, hCoarse₀, hLo, hHi, hOcc⟩ := hCoarse hS
    let : NeZero coarse := ⟨hCoarse₀.ne'⟩
    obtain ⟨overlap, hOverlap, hOverlap'⟩ :=
      exists_coldSparsePressureOverlap b.side coarse hr hrK hζ hLo hHi
    have hT : T.val ≤ β₀⁻¹ := by
      simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr T.property) hβ₀).mpr hβ
    have hTR : T.val ≤ r := hT.trans (((le_max_right _ _).trans hR).trans
      (le_mul_of_one_le_left (zero_le_one.trans ((le_max_left _ _).trans hR)) hπ))
    have hCard : 1 ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast (Fintype.card_coe S).symm ▸ Finset.one_le_card.mpr hS
    have hTemp : T.val * Real.exp (-1) ≤ (Fintype.card S : ℝ) * r := calc
      _ ≤ T.val := mul_le_of_le_one_right T.property.le (Real.exp_le_one_iff.mpr (by norm_num))
      _ ≤ r := hTR
      _ ≤ _ := le_mul_of_one_le_left hr.le hCard
    have hGrowth : SparseTorusGrowth b.side z r K 108 ζ :=
      sparseTorusGrowth_subperiodWitnessSites_wide b.side hm hMesh hζ hζ₁.le V hV hValid
    have hPhysical := hPressure b v T hSectors hK hβ hPeriod hSide hr hrK hLo
      (by linarith only [hHi, hK]) hu huK hGain.le le_rfl μ hμ hμK z hGrowth
      overlap hOverlap hOverlap' hTemp hSupport
      (by simpa only [ColdSparseCoarseOccupancy, Fintype.card_coe] using hOcc)
    have hScale : 4 * A * (Fintype.card S : ℝ) * r ^ 3 =
        massDensity * ((S.card : ℝ) * R ^ 3) := by
      rw [Fintype.card_coe]
      dsimp only [massDensity, r]
      ring
    rw [← hScale]
    exact hPhysical
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    let : IsEmpty S := ⟨fun x ↦ hS ⟨x.val, x.property⟩⟩
    have hf : f = fun _ ↦ 0 := by
      funext x
      simp [f, sparseTorusEnvelopeReal]
    have hZ : 0 < interactionPartitionFunction b v T := by
      have hSame : b.withParticles b.particles = b := by cases b; rfl
      simpa only [hSame] using hSectors b.particles le_rfl
    rw [hf, staticFieldMaxSectorRatio_zeroField b v T μ hZ hSupport, Real.log_one, hemp]
    simp


end
end BoseEinstein
