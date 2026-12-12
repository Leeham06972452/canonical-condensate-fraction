import BoseEinstein.CanonicalColdWeightedBridgeSplit
import BoseEinstein.CanonicalMarkedWeightedIrregularCover
import BoseEinstein.SparseFieldSmoothingGaussian
import BoseEinstein.OpenArmPinnedPathReverse

/-! # Uniform all-winding exponential moments of the site incidence -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.FreeVisits
open scoped ENNReal Classical

open private exists_prefixTime_of_le exists_suffixTime_of_le from BoseEinstein.PathCovering
open private freeEndpoint_mul_lintegral_pinned_eq_weighted from BoseEinstein.CanonicalColdWeightedBridgeSplit

noncomputable section

private theorem canonicalPathVisitedSites_card_split_le {L : SideLength} {m : ℕ} (S : Finset (Child m))
    (center : Child m → Torus L) (R : ℝ) (ω : ConfigurationPath 1 L)
    (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1) :
    (canonicalPathVisitedSites S center R ω).card ≤
      (canonicalPathVisitedSites S center R (configurationPrefix 1 L u ω)).card +
        (canonicalPathVisitedSites S center R (configurationSuffix 1 L u ω)).card := by
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  obtain ⟨hiS, q, hq⟩ := Finset.mem_filter.mp hi
  rcases le_total q u with hqu | huq
  · obtain ⟨s, hs⟩ := exists_prefixTime_of_le u q hu hqu
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, s, by
      change torusDistance L (ω (prefixTime u s) 0) (center i) ≤ _
      rwa [hs]⟩)
  · obtain ⟨s, hs⟩ := exists_suffixTime_of_le u q hu' huq
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, s, by
      change torusDistance L (ω (suffixTime u s) 0) (center i) ≤ _
      rwa [hs]⟩)

private theorem canonicalPathVisitedSites_reverse {L : SideLength} {m : ℕ} (S : Finset (Child m))
    (center : Child m → Torus L) (R : ℝ) (ω : ConfigurationPath 1 L) :
    canonicalPathVisitedSites S center R (reverseConfigurationPath 1 L ω) = canonicalPathVisitedSites S center R ω := by
  ext i
  simp only [canonicalPathVisitedSites, Finset.mem_filter]
  refine and_congr_right (fun _ ↦ ?_)
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨reverseTime q, hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨reverseTime q, ?_⟩
    simpa only [reverseConfigurationPath_apply, reverseTime_reverse] using hq

private theorem bridgeEndpointKernel_add_weight (b : Box) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints b) {f g : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    bridgeEndpointKernel b t (fun ω ↦ f ω + g ω) e =
      bridgeEndpointKernel b t f e + bridgeEndpointKernel b t g e := by
  have hfg : Measurable (fun ω ↦ f ω + g ω) := hf.add hg
  rw [← freeEndpoint_mul_lintegral_pinned_eq_weighted b ht e hfg,
    lintegral_add_left hf, mul_add, freeEndpoint_mul_lintegral_pinned_eq_weighted b ht e hf,
    freeEndpoint_mul_lintegral_pinned_eq_weighted b ht e hg]

set_option maxHeartbeats 1800000 in
/-- At any fixed arm duration the all-winding unnormalized bridge has
bounded full site-incidence exponential moments, uniformly in its pins,
in the torus size above the heat scale, and in the number of sites.
The constant has no dependence on the parent inverse temperature. -/
theorem exists_uniform_bridgeEndpointKernel_meshVisitorExp_le {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (L : SideLength) {m : ℕ}, 0 < m → t ≤ L.val ^ 2 →
      ∀ (S : Finset (Child m)) (center : Child m → Torus L),
      (∀ i ∈ S, center i ∈ torusMeshCell L i) → ∀ (q : ℕ) {R : ℝ},
      2 * (R + 3) < (q : ℝ) * torusMeshWidth L m →
      ∀ (E : Set (ConfigurationPath 1 L)) (e : LabelledEndpoints ⟨1, L⟩),
        bridgeEndpointKernel ⟨1, L⟩ (t + t)
          (fun ω ↦ ENNReal.ofReal (Real.exp (testedMeshVisitorWeight S center R q η E ω))) e ≤ C := by
  obtain ⟨D, hD, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let K := ENNReal.ofReal (D / (Real.sqrt t) ^ 3)
  let M := ∫⁻ u, freeUnitCoverWeight (2 * η) u ∂freeHalfIncrementLaw t
  have hM : M ≠ ∞ := lintegral_freeUnitCoverWeight_ne_top ht (by positivity)
  refine ⟨K * M + K * M, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩, ?_⟩
  intro L m hm hSide S center hHome q R hRadius E e
  let b : Box := ⟨1, L⟩
  let d : ℝ := (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)
  let W (θ : ℝ) := testedMeshVisitorWeight S center R q θ (univ : Set (ConfigurationPath 1 L))
  let f (ω : ConfigurationPath 1 L) := ENNReal.ofReal (Real.exp (W (2 * η) ω))
  let u := subperiodCutTime t t ht ht
  let F (ω : ConfigurationPath 1 L) := f (configurationPrefix 1 L u ω)
  let G (ω : ConfigurationPath 1 L) := f (configurationSuffix 1 L u ω)
  have hf : Measurable f := (measurable_testedMeshVisitorWeight S center R q (2 * η) MeasurableSet.univ).exp.ennreal_ofReal
  have hF : Measurable F := hf.comp (configurationPrefix_continuous 1 L u).measurable
  have hG : Measurable G := hf.comp (configurationSuffix_continuous 1 L u).measurable
  have hDenom : 0 < d := by dsimp [d]; positivity
  have hPoint (ω : ConfigurationPath 1 L) : ENNReal.ofReal (Real.exp (testedMeshVisitorWeight S center R q η E ω)) ≤
      F ω + G ω := by
    have hSplit := canonicalPathVisitedSites_card_split_le S center R ω u
      (subperiodCutTime_pos ht ht) (subperiodCutTime_lt_one ht ht)
    have hScore : testedMeshVisitorWeight S center R q η E ω ≤
        W η (configurationPrefix 1 L u ω) + W η (configurationSuffix 1 L u ω) := by
      calc
        _ ≤ W η ω := by
          by_cases h : ω ∈ E
          · simp only [testedMeshVisitorWeight, W, indicator_of_mem h, indicator_of_mem (mem_univ ω)]
            exact le_rfl
          · rw [testedMeshVisitorWeight, indicator_of_notMem h]
            exact testedMeshVisitorWeight_nonneg S center R q hη univ ω
        _ ≤ _ := by
          simp only [W, testedMeshVisitorWeight, indicator_univ]
          rw [← add_div, ← mul_add]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hSplit) hη) hDenom.le
    have hDouble (p : ConfigurationPath 1 L) : W (2 * η) p = 2 * W η p := by
      simp only [W, testedMeshVisitorWeight, indicator_univ]
      ring
    rcases le_total (W η (configurationPrefix 1 L u ω)) (W η (configurationSuffix 1 L u ω)) with h | h
    · apply le_trans _ (le_add_self : G ω ≤ F ω + G ω)
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [hDouble]
      linarith
    · apply le_trans _ (le_self_add : F ω ≤ F ω + G ω)
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [hDouble]
      linarith
  have hHeat' (p : LabelledEndpoints b) : bridgeEndpointKernel b t (fun _ ↦ 1) p ≤ K := by
    rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
    refine (hHeat L ht hSide (p.1 0) (p.2 0)).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_of_le_one_right (div_nonneg hD (by positivity))
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hRow (X : Configuration b) : (∫⁻ Y, bridgeEndpointKernel b t f (X, Y)) ≤ M := by
    rw [lintegral_bridgeEndpointKernel_row_eq_fixedStart b ht hf]
    have hV (w : CoordinatePaths 1) :
        f (freeTrajectory 1 L t w X) ≤ freeUnitCoverWeight (2 * η) (canonicalVisitorFreeIncrement t w) := by
      have hCount := card_canonicalPathVisitedSites_le_cover hm S center hHome q hRadius t w X
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      change W (2 * η) (freeTrajectory 1 L t w X) ≤
        (2 * η) * (pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w) : ℝ)
      simp only [W, testedMeshVisitorWeight, indicator_univ]
      apply (div_le_iff₀ hDenom).mpr
      have hc : ((canonicalPathVisitedSites S center R (freeTrajectory 1 L t w X)).card : ℝ) ≤
          d * (pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w) : ℝ) := by
        dsimp only [d]
        exact_mod_cast hCount
      simpa only [mul_assoc, mul_comm d] using mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * η)
    exact (lintegral_mono hV).trans_eq ((measurePreserving_canonicalVisitorFreeIncrement t).lintegral_comp
      (measurable_freeUnitCoverWeight _))
  have hRev : f ∘ reverseConfigurationPath 1 L = f := by
    funext ω
    simp only [f, W, Function.comp_apply, testedMeshVisitorWeight, indicator_univ, canonicalPathVisitedSites_reverse]
  have hCol (Y : Configuration b) : (∫⁻ X, bridgeEndpointKernel b t f (X, Y)) ≤ M := by
    have h (X : Configuration b) : bridgeEndpointKernel b t f (X, Y) = bridgeEndpointKernel b t f (Y, X) := by
      have h := bridgeEndpointKernel_comp_reverse b t (X, Y) hf
      rwa [hRev] at h
    simp_rw [h]
    exact hRow Y
  have hK (X : Configuration b) : Measurable (fun Y ↦ bridgeEndpointKernel b t f (X, Y)) :=
    (measurable_bridgeEndpointKernel b t hf).comp (measurable_const.prodMk measurable_id)
  have hK' (Y : Configuration b) : Measurable (fun X ↦ bridgeEndpointKernel b t f (X, Y)) :=
    (measurable_bridgeEndpointKernel b t hf).comp (measurable_id.prodMk measurable_const)
  have hLeft : bridgeEndpointKernel b (t + t) F e ≤ K * M := by
    have h : bridgeEndpointKernel b (t + t) F e = ∫⁻ Y,
        bridgeEndpointKernel b t f (e.1, Y) * bridgeEndpointKernel b t (fun _ ↦ 1) (Y, e.2) := by
      simpa only [mul_one] using bridgeEndpointKernel_subperiodCut_product b ht ht e hf
        (w₂ := fun _ ↦ 1) measurable_const
    rw [h]
    exact (lintegral_mono (fun Y ↦ mul_le_mul' le_rfl (hHeat' (Y, e.2)))).trans (by
      rw [lintegral_mul_const _ (hK e.1), mul_comm]
      exact mul_le_mul' le_rfl (hRow e.1))
  have hRight : bridgeEndpointKernel b (t + t) G e ≤ K * M := by
    have h : bridgeEndpointKernel b (t + t) G e = ∫⁻ X,
        bridgeEndpointKernel b t (fun _ ↦ 1) (e.1, X) * bridgeEndpointKernel b t f (X, e.2) := by
      simpa only [one_mul] using bridgeEndpointKernel_subperiodCut_product b ht ht e
        (w₁ := fun _ ↦ 1) measurable_const hf
    rw [h]
    exact (lintegral_mono (fun X ↦ mul_le_mul' (hHeat' (e.1, X)) le_rfl)).trans (by
      rw [lintegral_const_mul _ (hK' e.2)]
      exact mul_le_mul' le_rfl (hCol e.2))
  refine (bridgeEndpointKernel_mono_weight b (t + t) e hPoint).trans ?_
  rw [bridgeEndpointKernel_add_weight b (add_pos ht ht) e hF hG]
  exact add_le_add hLeft hRight

end
end BoseEinstein
