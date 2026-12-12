import BoseEinstein.ColdCutProbeConstruction
import BoseEinstein.ColdCutProbeTiltState
import BoseEinstein.CanonicalTerminalCountMean
import BoseEinstein.CanonicalSubperiodColdShortageScale
import BoseEinstein.CanonicalSubperiodActualShortageReduction

/-! A physical smooth cutoff for the trimmed meshes in the cold shortage bound. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.PeriodicCutoff
open scoped ENNReal Classical

open private meshCoordinate torusTrimmedMeshInterval torusMeshWidth_pos from BoseEinstein.TorusUniformMesh
open private volume_real_canonicalSubperiodTrimmedUnion from BoseEinstein.CanonicalSubperiodColdShortageScale
open private map_canonicalLoopMeasure_closing_eq_cut from BoseEinstein.CanonicalSubperiodActualShortageReduction

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem coldProbeInterior_subset_trimmedCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Child m) : coldProbeInterior L (torusMeshWidth L m / 4) (torusMeshCenter L i) ⊆
      torusTrimmedMeshCell L i (1 / 4) := by
  intro x hx
  apply mem_univ_pi.mpr
  intro j
  let d := torusMeshWidth L m
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd : 0 < d := torusMeshWidth_pos L hm
  have hL : d * (m : ℝ) = L.val := div_mul_cancel₀ _ hmR.ne'
  let z := d * ((i j).val + 1 / 2 : ℝ)
  have hdist : dist (x j) (torusMeshCenter L i j) < d / 4 := mem_univ_pi.mp hx j
  rw [dist_eq_norm] at hdist
  obtain ⟨t, ht, _, hnorm⟩ := centered_representative L.val (x j - torusMeshCenter L i j)
  have habs : |t| < d / 4 := hnorm ▸ hdist
  have hlo : d * ((i j).val + 1 / 4 : ℝ) < z + t := by dsimp only [z]; linarith only [(abs_lt.mp habs).1]
  have hhi : z + t < d * ((i j).val + 1 - 1 / 4 : ℝ) := by dsimp only [z]; linarith only [(abs_lt.mp habs).2]
  have hmj : ((i j).val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (i j).isLt
  have hChart : z + t ∈ Ioc 0 (0 + L.val) := by
    rw [zero_add]
    refine ⟨lt_of_le_of_lt (by positivity) hlo, hhi.le.trans ?_⟩
    rw [← hL]
    exact mul_le_mul_of_nonneg_left (by linarith only [hmj]) hd.le
  have hp : ((z + t : ℝ) : AddCircle L.val) = x j := by
    rw [AddCircle.coe_add, ht]
    change torusMeshCenter L i j + (x j - torusMeshCenter L i j) = x j
    abel
  change ((AddCircle.equivIoc L.val 0) (x j)).val ∈ Ioc _ _
  rw [← hp, AddCircle.equivIoc_coe_eq hChart]
  exact ⟨hlo, hhi.le⟩

/-- The cutoff supported in the central half-cells equals one on the
concentric quarter-cells and has a uniform inverse-square gradient bound. -/
theorem exists_canonicalColdTrimmedCutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : SideLength) {m : ℕ}, 0 < m → ∀ (S : Finset (Child m)),
      let radius := torusMeshWidth L m
      let U := ⋃ j ∈ S, torusTrimmedMeshCell L j (1 / 4)
      let inner := coldProbeHalfRegion L S (torusMeshCenter L) (radius / 4)
      ∃ η : Torus L → ℝ, Continuous η ∧ ContDiff ℝ smoothOrder (coldProbeLift L η) ∧
        (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ inner, η x = 1) ∧ (∀ x ∉ U, η x = 0) ∧
        ∀ x, (∑ j, coldProbePartial L η j x ^ 2) ≤ C / radius ^ 2 := by
  obtain ⟨C, hC, hCutoff⟩ := coldProbeCutoff_mesh_spec (relativeSide := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun L m hm S ↦ ?_⟩
  let radius := torusMeshWidth L m
  let U := ⋃ j ∈ S, torusTrimmedMeshCell L j (1 / 4)
  let inner := coldProbeHalfRegion L S (torusMeshCenter L) (radius / 4)
  let η := coldProbeCutoff L S (torusMeshCenter L) (radius / 4)
  have hCut := hCutoff L hm S
  dsimp only at hCut
  rw [show (1 / 2 : ℝ) * torusMeshWidth L m / 2 = radius / 4 by dsimp only [radius]; ring] at hCut
  obtain ⟨hCont, hSmooth, hSandwich, hGrad, _⟩ := hCut
  have hRange (x : Torus L) : η x ∈ Icc (0 : ℝ) 1 :=
    ⟨(indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hSandwich x).1,
      (hSandwich x).2.1.trans ((indicator_le_self' (fun _ _ ↦ zero_le_one)) x)⟩
  refine ⟨η, hCont, hSmooth, hRange, ?_, ?_, hGrad⟩
  · intro x hx
    have h := (hSandwich x).1
    change inner.indicator (fun _ ↦ (1 : ℝ)) x ≤ η x at h
    rw [indicator_of_mem hx] at h
    exact (hRange x).2.antisymm h
  · intro x hx
    have hOut : x ∉ coldProbeRegion L S (torusMeshCenter L) (radius / 4) := by
      simp only [coldProbeRegion, mem_iUnion]
      rintro ⟨i, hi, hxi⟩
      exact hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, coldProbeInterior_subset_trimmedCell L hm i hxi⟩⟩)
    have h := (hSandwich x).2.1
    rw [indicator_of_notMem hOut] at h
    exact h.antisymm (hRange x).1

/-- The unperturbed occupation of a physical cut region is its volume
times the exact canonical particle density. -/
theorem integral_canonicalCutLaw_cutProbeCount (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    (∫ X, cutProbeCount b A X ∂canonicalCutLaw b v T) =
      (b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure (Torus b.side)).real A := by
  have hCount : Measurable (cutProbeCount b A) := measurable_cutFieldSum b (measurable_const.indicator hA)
  rw [← map_canonicalLoopMeasure_closing_eq_cut b v T,
    integral_map measurable_snd.fst.snd.aemeasurable hCount.aestronglyMeasurable]
  convert integral_canonicalTerminalTotalCount b v T hZ hA using 1
  apply integral_congr_ae
  filter_upwards with p
  unfold canonicalTerminalCount cutProbeCount cutFieldSum canonicalPhaseZeroPosition
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.2.1.2 j ∈ A <;> simp [h]

/-- The thermal normalization cost of a supported soft field is bounded
by the exact mean count in the same trimmed union. -/
theorem integral_canonicalCutLaw_trimmedField_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {m : ℕ} (hm : 0 < m) (S : Finset (Child m))
    {η : Torus b.side → ℝ} (hMeas : Measurable η) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ x ∉ ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4), η x = 0) :
    (∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X ∂canonicalCutLaw b v T) ≤
      (b.particles : ℝ) / b.side.val ^ 3 * ((S.card : ℝ) * (torusMeshWidth b.side m / 2) ^ 3) := by
  let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
  let μ := canonicalCutLaw b v T
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hU : MeasurableSet U := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hField (x : Torus b.side) : η x ^ 2 ≤ U.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ U
    · simpa only [indicator_of_mem hx] using pow_le_one₀ (hη x).1 (hη x).2
    · rw [indicator_of_notMem hx, hSupport x hx]
      norm_num
  have hCount (X : Configuration b) : cutProbeCount b U X ≤ b.particles := by
    calc
      _ ≤ ∑ _i : Fin b.particles, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        (indicator_le_self' (fun _ _ ↦ zero_le_one)) (X i)
      _ = _ := by simp
  have hCount₀ (X : Configuration b) : 0 ≤ cutProbeCount b U X := by
    unfold cutProbeCount cutFieldSum
    exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) (X i)
  have hF (X : Configuration b) : cutFieldSum b (fun x ↦ η x ^ 2) X ≤ cutProbeCount b U X :=
    Finset.sum_le_sum fun _ _ ↦ hField _
  have hF₀ (X : Configuration b) : 0 ≤ cutFieldSum b (fun x ↦ η x ^ 2) X :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hInt (g : Configuration b → ℝ) (hg : Measurable g) (h0 : ∀ X, 0 ≤ g X)
      (h1 : ∀ X, g X ≤ b.particles) : Integrable g μ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound hg.aestronglyMeasurable b.particles (Filter.Eventually.of_forall fun X ↦ by
      simpa only [Real.norm_of_nonneg (h0 X)] using h1 X)
  refine (integral_mono (hInt _ (measurable_cutFieldSum b (hMeas.pow_const 2)) hF₀
    (fun X ↦ (hF X).trans (hCount X))) (hInt _ (measurable_cutFieldSum b (measurable_const.indicator hU))
    hCount₀ hCount) hF).trans_eq ?_
  change (∫ X, cutProbeCount b U X ∂canonicalCutLaw b v T) = _
  rw [integral_canonicalCutLaw_cutProbeCount b v T hZ hU, volume_real_canonicalSubperiodTrimmedUnion b.side hm S]

set_option maxHeartbeats 1300000 in
/-- The actual hard-sphere cutoff trial supplies the time-cut Laplace
bound from the static pressure barrier and the spectral variational comparison. -/
theorem canonicalColdTrimmedCut_laplace_of_variational (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {η : Torus b.side → ℝ} (hMeas : Measurable η)
    (hSmooth : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ x ∉ ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4), η x = 0)
    {K field barrier : ℝ} (hK₀ : 0 ≤ K) (hGrad : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    (hCost : 0 < field + K)
    (hTemp : T.val * ((b.particles : ℝ) / b.side.val ^ 3 * ((S.card : ℝ) *
      (torusMeshWidth b.side m / 2) ^ 3)) ≤ barrier / 2)
    (hBarrier : barrier ≤ -canonicalStaticFieldPressure b (.hardSphere a) T (fun x ↦ η x ^ 2) (-field))
    (hVariational : ∀ s : SectorSpectralTrial b (.hardSphere a),
      -canonicalStaticFieldPressure b (.hardSphere a) T (fun x ↦ η x ^ 2) (-field) ≤
        s.energy - T.val * s.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          field * ∑' j, s.weight j * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X *
            ‖(formEmbedding b (.hardSphere a) (s.state j)).val X‖ ^ 2) :
    (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
      Real.exp (-(barrier / (2 * (field + K)))) := by
  let s := coldCutGibbsTrial b a T hMeas hSmooth hη hK₀ hGrad (z := 1) zero_le_one hZ
  let E := s.energy - T.val * s.entropy - canonicalFreeEnergy b (.hardSphere a) T
  let G := cutFieldSum b (fun x ↦ η x ^ 2)
  let μ := canonicalCutLaw b (.hardSphere a) T
  have hOccupation : HasSum (fun j ↦ s.weight j * ∫ X, G X *
      ‖(formEmbedding b (.hardSphere a) (s.state j)).val X‖ ^ 2) (staticFieldTiltedMean μ G (-1)) :=
    coldCutGibbsTrial_occupation_hasSum b a T hMeas hSmooth hη hK₀ hGrad (z := 1) zero_le_one hZ
  have hStatic := hVariational s
  change _ ≤ E + field * (∑' j, s.weight j * ∫ X, G X *
      ‖(formEmbedding b (.hardSphere a) (s.state j)).val X‖ ^ 2) at hStatic
  rw [hOccupation.tsum_eq] at hStatic
  have hTilt : E ≤ -T.val * Real.log (staticFieldPartitionRatio μ G (-1)) + K * staticFieldTiltedMean μ G (-1) := by
    simpa only [one_pow, one_mul] using coldCutGibbsTrial_excessFreeEnergy_le b a T hMeas hSmooth hη
      hK₀ hGrad (z := 1) zero_le_one hZ
  have hMean := integral_canonicalCutLaw_trimmedField_le b (.hardSphere a) T hZ hm S hMeas hη hSupport
  have hResult := canonicalColdCut_laplace_le b (.hardSphere a) T hZ hMeas hη hCost hTemp hMean hBarrier hStatic hTilt
  simpa only [staticFieldPartitionRatio, neg_mul, one_mul] using hResult

end
end BoseEinstein
