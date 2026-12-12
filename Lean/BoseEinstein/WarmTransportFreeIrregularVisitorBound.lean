import BoseEinstein.WarmTransportIrregularHalfPath
import BoseEinstein.ColdNativeBrownianSubperiod
import BoseEinstein.ColdNativeScoreCaps

/-! Uniform free visiting-irregular mass on the warm half-period scale. -/

namespace BoseEinstein

open MeasureTheory Set Filter GoodSiteRouting MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical Topology

open private tendsto_goodSiteOscillationTime_zero tendsto_goodSiteOscillationCutoff_zero
  from BoseEinstein.CanonicalMarkedIrregularityLimit
open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

set_option maxHeartbeats 2100000 in
/-- The actual free half-path visiting-irregular mass is bounded by a
local cubic volume times any fixed power of the regularity parameter,
uniformly up to any fixed positive duration and over the rounded mesh. -/
theorem exists_eventually_freePathLaw_warmTransportIrregularVisitorEvent_le
    {tMax : ℝ} (htMax : 0 < tMax) (p : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ reg : ℝ in 𝓝[>] 0, ∀ {t : ℝ}, 0 < t → t ≤ tMax →
      ∀ (L : SideLength), 1 ≤ L.val → ∀ {m : ℕ}, 0 < m → 1 ≤ torusMeshWidth L m →
        ∀ site : Child m,
        freePathLaw 1 L t (warmTransportIrregularVisitorEvent L t
          (200 * torusMeshWidth L m) reg (torusMeshCenter L site)) ≤
          ENNReal.ofReal (K * (200 * torusMeshWidth L m + 3) ^ 3 * reg ^ p) := by
  let q := coldNativeSiteOverlap
  let η := (((2 * q + 1) ^ 3 : ℕ) : ℝ)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨N, hN, hFree⟩ := exists_uniform_freeTestedMeshVisitorWeight_le htMax hη.le
  obtain ⟨c, hc, M, hM, hWiener⟩ := exists_goodSiteProjectedIrregular_wiener_bound
  refine ⟨N.toReal * (4 * Real.pi), by positivity, ?_⟩
  have hNoiseLim := tendsto_scaled_goodSiteIrregularWienerBound_toReal_zero htMax hc hM (2 * p)
  have hSmall := hNoiseLim.eventually_lt_const zero_lt_one
  have hTime (j : Bool) := (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero j)).2 tMax htMax
  have hCut (j : Bool) := (tendsto_order.1 (tendsto_goodSiteOscillationCutoff_zero j)).2 (1 / 2) (by norm_num)
  filter_upwards [show ∀ᶠ reg : ℝ in 𝓝[>] 0, 0 < reg from self_mem_nhdsWithin,
    hSmall, hTime false, hTime true, hCut false, hCut true] with reg hReg hNoise hTime₀ hTime₁ hCut₀ hCut₁
  intro t ht ht' L hL m hm hr site
  let R := 200 * torusMeshWidth L m
  let x := torusMeshCenter L site
  let E := goodSiteProjectedIrregular L tMax reg
  let A : Set (CoordinatePaths 1) := {w | freeTrajectory 1 L tMax w 0 ∈ E}
  let S : Finset (Child m) := {site}
  let F := testedMeshVisitorWeight S (torusMeshCenter L) R q η E
  let W (ω : ConfigurationPath 1 L) := ENNReal.ofReal (Real.exp (F ω) - 1)
  have hE : MeasurableSet E := measurableSet_goodSiteProjectedIrregular L tMax reg
  have hA : MeasurableSet A := hE.preimage ((freeTrajectory_continuous 1 L tMax).measurable.comp
    (measurable_id.prodMk measurable_const))
  have hSupport (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩)
      (hw : freeTrajectory 1 L tMax w X ∈ E) : w ∈ A :=
    (goodSiteProjectedIrregular_freeTrajectory_iff L tMax reg w X).mp hw
  have hClock (j : Bool) : goodSiteOscillationTime reg j ≤ tMax := by
    cases j
    · exact hTime₀.le
    · exact hTime₁.le
  have hCutoff (j : Bool) : goodSiteOscillationCutoff reg j < L.val / 2 := by
    cases j
    · linarith only [hCut₀, hL]
    · linarith only [hCut₁, hL]
  have hNoise' : (coordinateWiener 1) A ≤ ENNReal.ofReal (reg ^ (2 * p)) := by
    refine (hWiener L htMax hReg hClock).trans ?_
    change goodSiteIrregularWienerBound tMax reg c M ≤ _
    rw [← ENNReal.ofReal_toReal (goodSiteIrregularWienerBound_ne_top tMax reg c hM)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hReg.le, ← div_eq_inv_mul] at hNoise
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hReg _)).mp hNoise).le.trans_eq (one_mul _)
  have hNoiseRoot : ((coordinateWiener 1) A) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (reg ^ p) := by
    refine (ENNReal.rpow_le_rpow hNoise' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (x := reg ^ (2 * p)) (p := (1 / 2 : ℝ))
      (Real.rpow_nonneg hReg.le _) (by norm_num),
      ← Real.rpow_mul hReg.le, show 2 * p * (1 / 2 : ℝ) = p by ring]
  have hMoment := hFree L hm S (torusMeshCenter L) (fun i _ ↦ sparseMeshCenter_mem L hm i) q
    (show 0 ≤ R by unfold R; positivity) (coldNativeSiteOverlap_geometry L hm hr).2 hE hA hSupport
  have hDom (ω : ConfigurationPath 1 L) :
      (warmTransportIrregularVisitorEvent L tMax R reg x).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ W ω := by
    by_cases h : ω ∈ warmTransportIrregularVisitorEvent L tMax R reg x
    · rw [indicator_of_mem h]
      have hE' : ω ∈ E := by
        obtain ⟨ζ, hζ⟩ := exists_pathLift ω
        exact goodSiteLiftIrregular_mem_projected htMax hReg hClock hCutoff hζ
          ((goodSiteLiftIrregular_iff_exactProjected hCutoff hζ).mpr h.2)
      have hSites : canonicalPathVisitedSites S (torusMeshCenter L) R ω = S := by
        ext i
        simp only [canonicalPathVisitedSites, Finset.mem_filter, S, Finset.mem_singleton]
        exact ⟨And.left, fun hi ↦ ⟨hi, hi ▸ h.1⟩⟩
      unfold W F testedMeshVisitorWeight
      rw [indicator_of_mem hE', hSites, show S.card = 1 from Finset.card_singleton site, Nat.cast_one, mul_one,
        div_self hη.ne']
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith only [Real.add_one_le_exp 1]
    · rw [indicator_of_notMem h]
      exact zero_le
  refine (freePathLaw_warmTransportIrregularVisitorEvent_mono_duration L ht ht' R reg x).trans ?_
  rw [← lintegral_indicator_one (measurableSet_warmTransportIrregularVisitorEvent L tMax R reg x)]
  refine (lintegral_mono hDom).trans (hMoment.trans ?_)
  refine (mul_le_mul' le_rfl hNoiseRoot).trans_eq ?_
  rw [show S.card = 1 from Finset.card_singleton site, Nat.cast_one, mul_one, ← ENNReal.ofReal_toReal hN,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, R]
  ring

end
end BoseEinstein
