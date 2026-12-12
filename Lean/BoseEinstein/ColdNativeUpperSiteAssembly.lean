import BoseEinstein.ColdNativeUpperSiteBridges

/-! # A common localized kernel input for the three upper site tests -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private tendsto_goodSiteOscillationTime_zero tendsto_goodSiteOscillationCutoff_zero from BoseEinstein.CanonicalMarkedIrregularityLimit

noncomputable section

/-- The normalized removed-arc degree bound for a Gaussian fine-site cover. -/
def coldNativeUpperSiteDegreeBounds (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) [Nonempty S] (s h radius c scale : ℝ) (q : ℝ≥0∞) (Y : ℝ) : Prop :=
  let ψ (x : Torus b.side) := Real.exp (-c * coldCoverDistance b.side radius
    (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / scale)
  ∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T s h ψ q j ≤
    ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))

set_option maxHeartbeats 2400000 in
/-- Three localized kernel bounds give all the upper tests throughout a
duration band. The cap and the irregularity tilt are chosen before the
regularity parameter and the volume. -/
theorem exists_eventually_canonicalSubperiodJointSiteBounds_of_upperDegrees
    {t tmin : ℝ} (ht : 0 < t) (htmin : 0 < tmin) (YV YI YC : ℝ) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ (cV cI cC : ℝ) (CV CC : ℝ≥0∞) (qI : ℝ → ℝ≥0∞),
      0 < cV ∧ 0 < cI ∧ 0 < cC ∧ CV ≠ ∞ ∧ CC ≠ ∞ ∧ (∀ u, qI u ≠ ∞) ∧
      Tendsto (fun u ↦ (qI u).toReal) (𝓝[>] 0) (𝓝 0) ∧
      ∀ {ηV : ℝ}, 0 < ηV → ηV ≤ 1 → ∃ cap : ℕ,
      ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature),
        1 ≤ b.side.val → 8 * (t + t) ≤ b.side.val ^ 2 → 0 < interactionPartitionFunction b v T →
        (2 : ℝ) < T.val⁻¹ / 2 → t + t < T.val⁻¹ / 2 →
        ∀ {l r : ℝ}, 0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → tmin ≤ r → r ≤ t + t →
        ∀ {m n L : ℕ}, 0 < m → m = n * L → 2 ≤ torusMeshWidth b.side m →
        ∀ (period ζ quota : ℝ) (anchorCap visitorCap : ℕ), cap ≤ anchorCap → cap ≤ visitorCap →
        (∀ (V : Finset GoodSiteWitness.Position) (_hV : BalancedPeriodicSites n L period ζ V)
          (hValid : ∀ w ∈ V, ∀ j, w j < m),
          let S := subperiodWitnessSites V hValid
          ∀ hS : Nonempty S,
            letI := hS
            let R := torusMeshWidth b.side m
            coldNativeUpperSiteDegreeBounds b v T S (t + t) (4 * (t + t)) (201 * R) cV (t + t)
              (ENNReal.ofReal ηV * CV) YV ∧
            coldNativeUpperSiteDegreeBounds b v T S (t + t) (16 * (t + t)) (201 * R) cI (t + t) (qI u) YI ∧
            coldNativeUpperSiteDegreeBounds b v T S 2 8 (202 * R) (2 * cC) 8
              (ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * CC) YC) →
        (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V →
          canonicalSubperiodLiftedMeasure b v T l hr {x | ∀ w ∈ V, subperiodFineSiteTest (m := m)
            (canonicalSubperiodSiteShortageFailure b r (torusMeshWidth b.side m) u (u ^ (1 / 16 : ℝ))
              anchorCap visitorCap quota) x w} ≤ p ^ V.card) →
        CanonicalSubperiodJointSiteBounds b r (torusMeshWidth b.side m) u (u ^ (1 / 16 : ℝ))
          anchorCap visitorCap (m := m) (canonicalSubperiodLiftedMeasure b v T l hr) n L period ζ quota p := by
  obtain ⟨ηI, hηI, hBaseI⟩ := exists_coldNativeIrregularTilt (YI + Real.log 2) p hp hp₁
  obtain ⟨cV, CV, hcV, hCV, hVisit⟩ := exists_bridgeEndpointKernel_coldNativeVisitorScore_le_coverHeat ht
  obtain ⟨cI, qI, hcI, hqI, hIlim, hIrreg⟩ :=
    exists_bridgeEndpointKernel_coldNativeExtendedIrregularScore_le_coverHeat ht hηI.le
  obtain ⟨cC, hcC, CC, hCC, hClose⟩ := exists_eventually_canonicalColdCloseFailure_le_of_kernel
  refine ⟨cV, cI, cC, CV, CC, qI, hcV, hcI, hcC, hCV, hCC, hqI, hIlim, ?_⟩
  intro ηV hηV hηV₁
  obtain ⟨cap, hCap⟩ := exists_coldNativeVisitorCap_of_tilt (YV + Real.log 2) hηV hp hp₁
  refine ⟨cap, ?_⟩
  have hTime (j : Bool) : ∀ᶠ u : ℝ in 𝓝[>] 0, goodSiteOscillationTime u j < min tmin (t / 2) :=
    (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero j)).2 _ (lt_min htmin (by positivity))
  have hCutoff (j : Bool) : ∀ᶠ u : ℝ in 𝓝[>] 0, goodSiteOscillationCutoff u j < 1 / 2 :=
    (tendsto_order.1 (tendsto_goodSiteOscillationCutoff_zero j)).2 _ (by norm_num)
  filter_upwards [hClose YC hp, self_mem_nhdsWithin (s := Ioi 0), hTime false, hTime true,
    hCutoff false, hCutoff true] with u hCloseU hu ut0 ut1 uc0 uc1
  intro b v T hSide hLarge hZ h2 hCold l r hl hr hClock hrmin hrmax m n L hm hMesh hWidth
    period ζ quota anchorCap visitorCap hCapA hCapV hDegree hShortage
  let R := torusMeshWidth b.side m
  have hTimeU (j : Bool) : goodSiteOscillationTime u j ≤ r := by
    cases j
    · exact (ut0.le.trans (min_le_left _ _)).trans hrmin
    · exact (ut1.le.trans (min_le_left _ _)).trans hrmin
  have hTimeT (j : Bool) : 2 * goodSiteOscillationTime u j ≤ t := by
    cases j
    · linarith only [ut0.trans_le (min_le_right tmin (t / 2))]
    · linarith only [ut1.trans_le (min_le_right tmin (t / 2))]
  have hCutoffU (j : Bool) : goodSiteOscillationCutoff u j < b.side.val / 2 := by
    cases j <;> linarith only [uc0, uc1, hSide]
  have hWidth₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hWidth
  have hSideV : 2 * (t + t) ≤ b.side.val ^ 2 := by linarith only [ht, hLarge]
  refine canonicalSubperiodJointSiteBounds_of_nativeUpperMoments b v T hl hr hClock R u (u ^ (1 / 16 : ℝ))
    anchorCap visitorCap hMesh hηV.le hηI.le (hCap _ _ hCapA hCapV) hBaseI hu hTimeU hCutoffU ?_ ?_ hShortage
  · intro V hV S
    let hValid : ∀ w ∈ V, ∀ j, w j < m := fun w hw j ↦ hMesh ▸ hV.2.1 w hw j
    have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
    have hS : S.Nonempty := Finset.card_pos.mp (hCard ▸ Finset.card_pos.mpr hV.1)
    let : Nonempty S := hS.coe_sort
    have hD := hDegree V hV hValid (show Nonempty S from inferInstance)
    let ψV (x : Torus b.side) := Real.exp (-cV * coldCoverDistance b.side (201 * R)
      (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (t + t))
    let ψI (x : Torus b.side) := Real.exp (-cI * coldCoverDistance b.side (201 * R)
      (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (t + t))
    have hMeas (c : ℝ) : Measurable (fun x ↦ Real.exp (-c * coldCoverDistance b.side (201 * R)
        (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (t + t))) :=
      (((continuous_coldCoverDistance b.side _ _).measurable.pow_const 2).const_mul _ |>.div_const _).exp
    constructor
    · refine (coldNativeUpperSiteScoreMoment_le_of_longer b v T hr hrmax hCold hηV.le S MeasurableSet.univ
        MeasurableSet.univ (fun _ _ ↦ mem_univ _)).trans ?_
      rw [← hCard]
      exact coldNativeUpperSiteScoreMoment_le_of_kernel b v T (t + t) R (add_pos ht ht) hCold S hS hηV.le
        MeasurableSet.univ (4 * (t + t)) (ψ := ψV) (hMeas cV) (ENNReal.ofReal ηV * CV) YV
        (hVisit b hSideV hm hWidth₁ S hηV.le hηV₁) hD.1
    · refine (coldNativeUpperIrregularScoreMoment_le_of_longer b v T hr hrmax hCold hηI.le hu hTimeU S).trans ?_
      rw [← hCard]
      exact coldNativeUpperSiteScoreMoment_le_of_kernel b v T (t + t) R (add_pos ht ht) hCold S hS hηI.le
        (isOpen_coldNativeExtendedIrregular b.side (t + t) u).measurableSet
        (16 * (t + t)) (ψ := ψI) (hMeas cI) (qI u) YI (hIrreg b hLarge hm hWidth₁ S hu hTimeT) hD.2.1
  · intro V hV phase
    have hValid : ∀ w ∈ V, ∀ j, w j < m := fun w hw j ↦ hMesh ▸ hV.2.1 w hw j
    exact hCloseU b v T hSide hZ h2 hl hr hClock hm hWidth V hValid anchorCap visitorCap
      (fun hS ↦ (hDegree V hV hValid hS).2.2) phase

end
end BoseEinstein
