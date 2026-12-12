import BoseEinstein.CanonicalCloseProbePhysicalHeat
import BoseEinstein.CanonicalSubperiodColdBalancedTails

/-! # The physical cut occupation moment from integrated Gibbs coefficients -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1250000 in
/-- A geometric bound for the integrated normalized Gibbs coefficients
gives the occupation moment for the actual shifted child probes. -/
theorem exists_lintegral_canonicalCutLaw_closeProbeMoment_le_affine {t W : ℝ} (ht : 0 < t) (hW : 0 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Box),
      t ≤ b.side.val ^ 2 → ∀ {m n k : ℕ} (_hm : 0 < m) (hn : 0 < n),
      3 * torusMeshWidth b.side m ≤ W →
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (index : Child n ≃ G) (shape : Finset G)
        (S : Finset (Child k)) [Nonempty S] (R Q : ℝ),
      R + 3 * torusMeshWidth b.side m < Q →
      ∀ (s : Fin 3 → Bool) (offset : Child m → G) {z : ℝ}, 0 ≤ z →
      ∀ (a : {a : ℝ // 0 < a}) (T : Temperature), t + t < T.val⁻¹ / 2 →
      0 < partitionFunction (hardSphereEigenenergy b a) T →
      (∀ j ≤ b.particles, 0 < partitionFunction
        (hardSphereEigenenergy (b.withParticles (b.particles - j)) a) T) →
      ∀ Y : ℝ,
      let P := closeChildProbeRegion b.side hn index shape S R s offset
      let ψ := fun x ↦ Real.exp (-(2 * c) *
        coldCoverDistance b.side Q (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (4 * t + 4 * t))
      let q := ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * C
      (∀ j ≤ b.particles, ∀ g : Torus b.side → ColdTorusL2 b.side,
        (∀ y, g y =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side (4 * t + 4 * t) ψ x y : ℂ)) →
        (j.factorial : ℝ≥0∞)⁻¹ * q ^ j *
          (∫⁻ y : Configuration (b.withParticles j),
            ENNReal.ofReal (coldSmearedProductAffineMoment b (b.particles - j) j a T (t + t) (fun i ↦ g (y i)))) ≤
              ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y)) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (z * cutProbeCount b P x)) ∂canonicalCutLaw b (.hardSphere a) T) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  obtain ⟨c, hc, C, hC, hCoeff⟩ := exists_canonicalColdCloseProbeCoefficient_le_affineHeatMoment ht hW
  refine ⟨c, hc, C, hC, ?_⟩
  intro b hSide m n k hm hn hWidth G _ _ index shape S _ R Q hQ s offset z hz a T hShort hZ hZBath Y P ψ q hAffine
  let α : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let u := subperiodCutTime t t ht ht
  let F := closeProbeArcScore b.side P u z
  have hP : MeasurableSet P := measurableSet_closeChildProbeRegion b.side hn index shape S R s offset
  have hGeo (j : ℕ) (hj : j ≤ b.particles) :
      canonicalColdUnorderedScoreCoefficient b a T α (t + t) (add_pos ht ht) hShort j F ≤
        ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y) := by
    have hN : b.particles - j + j = b.particles := Nat.sub_add_cancel hj
    have hZfull : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - j + j)) a) T := by
      rw [hN]
      exact hZ
    obtain ⟨g, hg, hBound⟩ := hCoeff b hSide hm hn hWidth index shape S R Q hQ s offset z
      a T α hShort (b.particles - j) j (hZBath j hj) hZfull
    have hLhs : canonicalColdUnorderedScoreCoefficient (b.withParticles (b.particles - j + j)) a T α
        (t + t) (add_pos ht ht) hShort j F =
      canonicalColdUnorderedScoreCoefficient b a T α (t + t) (add_pos ht ht) hShort j F := by rw [hN]
    change canonicalColdUnorderedScoreCoefficient (b.withParticles (b.particles - j + j)) a T α
      (t + t) (add_pos ht ht) hShort j F ≤ _ at hBound
    rw [hLhs] at hBound
    exact hBound.trans (hAffine j hj g hg)
  rw [lintegral_canonicalCutLaw_closeProbeMoment_eq_arcCoefficients b a T hZ α
    (t + t) (add_pos ht ht) hShort u hP hz]
  calc
    _ ≤ ∑ j ∈ Finset.range (b.particles + 1), ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y) :=
      Finset.sum_le_sum (fun j hj ↦ hGeo j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ ≤ ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y) := ENNReal.sum_le_tsum _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = ENNReal.ofReal 2 by norm_num, mul_comm]

set_option maxHeartbeats 1250000 in
/-- The bound on the integrated physical Gibbs moments discharges the sole
occupation premise for the joint close-test tail at all three cuts. -/
theorem exists_canonicalSubperiod_closeFailure_le_pow_of_affineHeat {t W : ℝ} (ht : 0 < t) (hW : 0 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Box),
      t ≤ b.side.val ^ 2 → ∀ {m n k : ℕ} (_hm : 0 < m) (_hn : 0 < n) (_hk : 0 < k),
      3 * torusMeshWidth b.side m ≤ W →
      ∀ {G : Type} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
      (_index : Child n ≃ G) (shape : Finset G)
      (S : Finset (Child k)) [Nonempty S] (radius regularity clearance Q : ℝ) (anchorCap visitorCap q : ℕ),
      200 * radius + 3 * torusMeshWidth b.side m < Q →
      clearance < torusMeshWidth b.side (m * n) / 2 →
      2 * (200 * radius) + 3 * torusMeshWidth b.side m < (q : ℝ) * torusMeshWidth b.side k →
      (∀ i ∈ S, torusMeshCenter b.side i ∈ torusMeshCell b.side i) →
      ∀ {z : ℝ}, 0 ≤ z → ∀ (a : {a : ℝ // 0 < a}) (T : Temperature), t + t < T.val⁻¹ / 2 →
      0 < partitionFunction (hardSphereEigenenergy b a) T →
      (∀ j ≤ b.particles, 0 < partitionFunction
        (hardSphereEigenenergy (b.withParticles (b.particles - j)) a) T) →
      ∀ {l r : ℝ} (_hl : 0 < l) (hr : 0 < r), l + r = T.val⁻¹ / 2 →
      ∀ (Y : ℝ) (M p : ℝ≥0∞),
      let ψ := fun x ↦ Real.exp (-(2 * c) *
        coldCoverDistance b.side Q (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (4 * t + 4 * t))
      let charge := ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * C
      let base := ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (2 * z))
      (∀ j ≤ b.particles, ∀ g : Torus b.side → ColdTorusL2 b.side,
        (∀ y, g y =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side (4 * t + 4 * t) ψ x y : ℂ)) →
        (j.factorial : ℝ≥0∞)⁻¹ * charge ^ j *
          (∫⁻ y : Configuration (b.withParticles j),
            ENNReal.ofReal (coldSmearedProductAffineMoment b (b.particles - j) j a T (t + t) (fun i ↦ g (y i)))) ≤
              ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y)) →
      ENNReal.ofReal (Real.exp (Y + Real.log 2)) ≤ M ^ S.card →
      1 ≤ base → 8 * M ≤ p * base ^ (1 / (((2 * q + 1) ^ 3 * 8 : ℕ) : ℝ)) →
      ∀ phase, canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr {x | ∀ i ∈ S,
        canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase i x} ≤
          p ^ S.card := by
  obtain ⟨c, hc, C, hC, hMoment⟩ := exists_lintegral_canonicalCutLaw_closeProbeMoment_le_affine ht hW
  refine ⟨c, hc, C, hC, ?_⟩
  intro b hSide m n k hm hn hk hWidth G _ _ _ _ index shape S hS radius regularity clearance Q anchorCap visitorCap q
    hQ hClear hGeom hHome z hz a T hShort hZ hZBath l r hl hr hPeriod Y M p ψ charge base hAffine hSize hBase hScale
  have hNonempty : S.Nonempty := by
    obtain ⟨i⟩ := hS
    exact ⟨i.val, i.property⟩
  refine measure_canonicalSubperiod_closeFailure_le_pow_of_childProbes b (.hardSphere a) T hl hr hPeriod hZ
    hm hn hk index shape S hNonempty radius regularity clearance anchorCap visitorCap hClear q hGeom hHome
    hz M p (fun s offset ↦ ?_) hBase hScale
  exact (hMoment b hSide hm hn hWidth index shape S (200 * radius) Q hQ s offset hz a T hShort hZ hZBath
    Y hAffine).trans hSize

/-- Translate the joint close tail to the balanced witness positions
used by the physical good-site tests. -/
theorem measure_canonicalSubperiodWitness_closeFailure_le_pow
    (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hPeriod : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    {k : ℕ} (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < k)
    (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) (p : ℝ≥0∞) (phase : Fin 3)
    (hSite : let S := subperiodWitnessSites V hValid
      S.Nonempty → canonicalSubperiodLiftedMeasure b v T l hr
        {x | ∀ i ∈ S, canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase i x} ≤
          p ^ S.card) :
    canonicalSubperiodLiftedMeasure b v T l hr {x | ∀ w ∈ V, subperiodFineSiteTest (m := k)
      (canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap phase) x w} ≤
        p ^ V.card := by
  let μ := canonicalSubperiodLiftedMeasure b v T l hr
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hPeriod hZ
  let S := subperiodWitnessSites V hValid
  let test := canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap (m := k) phase
  have hEvent : {x | ∀ w ∈ V, subperiodFineSiteTest test x w} = {x | ∀ i ∈ S, test i x} := by
    ext x
    exact (forall_mem_subperiodWitnessSites_iff V hValid test x).symm
  change μ {x | ∀ w ∈ V, subperiodFineSiteTest test x w} ≤ _
  by_cases hS : S.Nonempty
  · rw [hEvent, ← card_subperiodWitnessSites V hValid]
    exact hSite hS
  · have hCard : V.card = 0 :=
      (card_subperiodWitnessSites V hValid).symm.trans (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS))
    rw [hCard, pow_zero]
    exact prob_le_one

end
end BoseEinstein
