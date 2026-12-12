import BoseEinstein.CanonicalSubperiodTerminalPopulation
import BoseEinstein.CanonicalPhysicalWeylInputs
import BoseEinstein.TerminalRetainedMarkMassLoss

/-! # Uniform cold population bounds for varying terminal widths -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology
open private terminalMeshCoordinate from BoseEinstein.CanonicalDeletionTerminalCube
open private cartesianCutVolume coherentCountWeight from BoseEinstein.CanonicalTerminalCoherentProjection
open private tendsto_integral_abs_countDensity from BoseEinstein.CanonicalTerminalTotalCountLimit
open private integral_abs_le_sqrt_integral_sq from BoseEinstein.TerminalRetainedMarkMassLoss

noncomputable section

private theorem zeroTorusTerminalCube_subset {L : SideLength} {a b : ℝ} (hab : a ≤ b) :
    zeroTorusTerminalCube L a ⊆ zeroTorusTerminalCube L b := by
  intro x hx
  simp only [zeroTorusTerminalCube, mem_univ_pi, mem_preimage] at hx ⊢
  exact fun j ↦ Ioc_subset_Ioc_right hab (hx j)

private theorem volumeReal_zeroTorusTerminalCube {L : SideLength} {a : ℝ} (ha : 0 ≤ a) (haL : a ≤ L.val) :
    (volume : Measure (Torus L)).real (zeroTorusTerminalCube L a) = a ^ 3 := by
  rw [Measure.real, volume_zeroTorusTerminalCube L ha haL, ENNReal.toReal_ofReal (pow_nonneg ha _)]

/-- At fixed volume the effect of rounding the cube is controlled by the
expected count in its symmetric difference and the change of normalizer. -/
theorem abs_canonicalSubperiodTerminalCountDeviation_zeroCube_sub_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcL : c ≤ b.side.val) (target : ℝ) :
    |canonicalSubperiodTerminalCountDeviation b v T (zeroTorusTerminalCube b.side a) target -
      canonicalSubperiodTerminalCountDeviation b v T (zeroTorusTerminalCube b.side c) target| ≤
      2 * b.density * ((c ^ 3 - a ^ 3) / c ^ 3) := by
  let μ := canonicalLoopMeasure b v T
  let P := zeroTorusTerminalCube b.side a
  let Q := zeroTorusTerminalCube b.side c
  let N (A : Set (Torus b.side)) (p : CanonicalLoopSample b) := canonicalTerminalCount b A (fun _ ↦ univ) p
  let U := a ^ 3
  let V := c ^ 3
  have hU : 0 < U := pow_pos ha _
  have hV : 0 < V := pow_pos (ha.trans_le hac) _
  have hUV : U ≤ V := pow_le_pow_left₀ ha.le hac _
  have hP : MeasurableSet P := measurableSet_zeroTorusTerminalCube _ _
  have hQ : MeasurableSet Q := measurableSet_zeroTorusTerminalCube _ _
  have hPV : (volume : Measure (Torus b.side)).real P = U := volumeReal_zeroTorusTerminalCube ha.le (hac.trans hcL)
  have hQV : (volume : Measure (Torus b.side)).real Q = V := volumeReal_zeroTorusTerminalCube (ha.le.trans hac) hcL
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hIP : Integrable (N P) μ := canonicalTerminalCount_integrable b P hP _ μ
  have hIQ : Integrable (N Q) μ := canonicalTerminalCount_integrable b Q hQ _ μ
  have hMeanP : (∫ p, N P p ∂μ) = b.density * U := by
    rw [integral_canonicalTerminalTotalCount b v T hZ hP, hPV]; rfl
  have hMeanQ : (∫ p, N Q p ∂μ) = b.density * V := by
    rw [integral_canonicalTerminalTotalCount b v T hZ hQ, hQV]; rfl
  have hMono (p : CanonicalLoopSample b) : N P p ≤ N Q p := by
    simp only [N, canonicalTerminalTotalCount_eq_localNumber]
    exact_mod_cast Finset.card_le_card (show localCellLabels P (canonicalPhaseZeroConfiguration b p) ⊆
      localCellLabels Q (canonicalPhaseZeroConfiguration b p) from fun j hj ↦ by
        simp only [localCellLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact zeroTorusTerminalCube_subset hac hj)
  have hNonneg (p : CanonicalLoopSample b) : 0 ≤ N P p := by
    simp only [N, canonicalTerminalTotalCount_eq_localNumber, Nat.cast_nonneg]
  let X (p : CanonicalLoopSample b) := N P p / U - target
  let Y (p : CanonicalLoopSample b) := N Q p / V - target
  let W (p : CanonicalLoopSample b) := (U⁻¹ - V⁻¹) * N P p + (N Q p - N P p) / V
  have hX : Integrable X μ := (hIP.div_const U).sub (integrable_const _)
  have hY : Integrable Y μ := (hIQ.div_const V).sub (integrable_const _)
  have hDiff : Integrable (fun p ↦ N Q p - N P p) μ := hIQ.sub hIP
  have hW : Integrable W μ := (hIP.const_mul _).add (hDiff.div_const _)
  have hInv : V⁻¹ ≤ U⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hU hUV
  have hPoint (p : CanonicalLoopSample b) : |(|X p| - |Y p|)| ≤ W p := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have hEq : X p - Y p = (U⁻¹ - V⁻¹) * N P p - (N Q p - N P p) / V := by
      dsimp only [X, Y]
      simp only [div_eq_mul_inv]
      ring
    rw [hEq]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hInv) (hNonneg p)),
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hMono p)) hV.le)])
  unfold canonicalSubperiodTerminalCountDeviation
  rw [hPV, hQV]
  change |(∫ p, |X p| ∂μ) - (∫ p, |Y p| ∂μ)| ≤ _
  rw [← integral_sub hX.abs hY.abs]
  refine (abs_integral_le_integral_abs.trans (integral_mono (hX.abs.sub hY.abs).abs hW hPoint)).trans_eq ?_
  rw [show (∫ p, W p ∂μ) = (∫ p, (U⁻¹ - V⁻¹) * N P p + (N Q p - N P p) / V ∂μ) from rfl,
    integral_add (hIP.const_mul _) (hDiff.div_const _), integral_const_mul, integral_div,
    integral_sub hIQ hIP, hMeanP, hMeanQ]
  change (U⁻¹ - V⁻¹) * (b.density * U) + (b.density * V - b.density * U) / V =
    2 * b.density * ((V - U) / V)
  field_simp [hU.ne', hV.ne']
  ring

private def coldReferenceCount (a : ℝ) : Measure ℕ :=
  cartesianCoherentCountMixture (localClosedCube 0 a) (condensatePhaseLaw 1) (fun (z : ℂ) _ ↦ z)

private def coldReferenceDeviation (a : ℝ) : ℝ :=
  ∫ n : ℕ, |(n : ℝ) / a ^ 3 - 1| ∂coldReferenceCount a

private theorem coldReferenceDeviation_le (a : ℝ) (ha : 0 < a) :
    coldReferenceDeviation a ≤ Real.sqrt (1 / a ^ 3) := by
  have h := cartesianCoherentCountMixture_constantPhase_moments a ha.le 1
  simp only [← coldReferenceCount.eq_def, one_pow] at h
  let _ : IsProbabilityMeasure (coldReferenceCount a) := h.1
  have hC := integral_terminalCount_centered_sq (coldReferenceCount a) (fun k : ℕ ↦ (k : ℝ))
    (d := 1) (D := 0) (pow_pos ha 3) h.2.1.1 h.2.2.1 h.2.1.2 (by simpa only [add_zero] using h.2.2.2)
  have hI : Integrable (fun k : ℕ ↦ (k : ℝ) / a ^ 3 - 1) (coldReferenceCount a) :=
    (h.2.1.1.div_const _).sub (integrable_const _)
  exact (integral_abs_le_sqrt_integral_sq hI hC.1).trans_eq (by rw [hC.2, zero_div, add_zero])

theorem tendsto_canonicalSubperiodTerminalCountDeviation_zeroCube
    {ι : Type*} {F : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ᶠ i in F, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hDensity : Tendsto (fun i ↦ (b i).density) F (𝓝 1)) {a : ℝ} (ha : 0 < a)
    (haL : ∀ᶠ i in F, a < (b i).side.val)
    (P₀ : Measure ℕ) [IsProbabilityMeasure P₀]
    (hRef : Integrable (fun k : ℕ ↦ (k : ℝ)) P₀ ∧
      (∫ k : ℕ, (k : ℝ) ∂P₀) = 1 * a ^ 3)
    (hLaw : ∀ k : ℕ, Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' cartesianTerminalCube a)).real {k}) F
      (𝓝 (P₀.real {k}))) :
    Tendsto (fun i ↦ canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i)
      (zeroTorusTerminalCube (b i).side a) 1) F (𝓝 (∫ n : ℕ, |(n : ℝ) / a ^ 3 - 1| ∂P₀)) := by
  let G (i : ι) := a < (b i).side.val ∧ 0 < interactionPartitionFunction (b i) (v i) (T i)
  let Q (i : ι) := zeroTorusTerminalCube (b i).side a
  let P (i : ι) := if G i then canonicalTerminalNumberLaw (b i) (v i) (T i) (Q i) else P₀
  let density (i : ι) := if G i then (b i).density else 1
  have hG : ∀ᶠ i in F, G i := haL.and hZ
  have hQ (i : ι) : MeasurableSet (Q i) := measurableSet_zeroTorusTerminalCube _ _
  let (i : ι) : IsProbabilityMeasure (P i) := by
    by_cases hi : G i
    · simpa only [P, ite_eq_left hi] using isProbabilityMeasure_canonicalTerminalNumberLaw (b i) (v i) (T i) hi.2 (hQ i)
    · simpa only [P, ite_eq_right hi] using (inferInstance : IsProbabilityMeasure P₀)
  have hMom (i : ι) : Integrable (fun k : ℕ ↦ (k : ℝ)) (P i) ∧
      (∫ k : ℕ, (k : ℝ) ∂P i) = density i * a ^ 3 := by
    by_cases hi : G i
    · have h := integral_canonicalTerminalNumberLaw (b i) (v i) (T i) hi.2 (hQ i)
      simpa only [P, density, ite_eq_left hi, Q, volumeReal_zeroTorusTerminalCube ha.le hi.1.le,
        Box.density, Box.volume] using h
    · simpa only [P, density, ite_eq_right hi] using hRef
  have hDen : Tendsto density F (𝓝 1) := hDensity.congr' (hG.mono fun i hi ↦ (ite_eq_left hi).symm)
  have hLawP (k : ℕ) : Tendsto (fun i ↦ (P i).real {k}) F (𝓝 (P₀.real {k})) := by
    refine (hLaw k).congr' (hG.mono fun i hi ↦ ?_)
    simp only [P, ite_eq_left hi, Q, zeroTorusTerminalCube_eq_positionLift_preimage (b i).side hi.1, cartesianTerminalCube]
  have h := tendsto_integral_abs_countDensity P P₀
    (V := fun _ ↦ a ^ 3) (fun _ ↦ pow_pos ha _) (pow_pos ha _) tendsto_const_nhds hDen
    (fun i ↦ (hMom i).1) hRef.1 (fun i ↦ (hMom i).2) hRef.2 hLawP
  refine h.congr' (hG.mono fun i hi ↦ ?_)
  simp only [P, ite_eq_left hi, ← integral_abs_canonicalTerminalTotalCount_eq_numberLaw (b i) (v i) (T i) (hQ i),
    canonicalSubperiodTerminalCountDeviation, Q, volumeReal_zeroTorusTerminalCube ha.le hi.1.le]

private theorem tendsto_canonicalSubperiodTerminalCountDeviation_zeroCube_cold
    {ι : Type*} {F : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ᶠ i in F, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hDensity : Tendsto (fun i ↦ (b i).density) F (𝓝 1)) {a : ℝ} (ha : 0 < a)
    (haL : ∀ᶠ i in F, a < (b i).side.val)
    (hLaw : ∀ k : ℕ, Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' cartesianTerminalCube a)).real {k}) F
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 a) (condensatePhaseLaw 1)
        (fun (z : ℂ) _ ↦ z)).real {k}))) :
    Tendsto (fun i ↦ canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i)
      (zeroTorusTerminalCube (b i).side a) 1) F (𝓝 (coldReferenceDeviation a)) := by
  have hC := cartesianCoherentCountMixture_constantPhase_moments a ha.le 1
  simp only [← coldReferenceCount.eq_def, one_pow] at hC
  have : IsProbabilityMeasure (coldReferenceCount a) := hC.1
  have hEq : cartesianCoherentCountMixture (localHalfOpenCube 0 a) (condensatePhaseLaw 1)
      (fun (z : ℂ) (_ : Fin 3 → ℝ) ↦ z) = coldReferenceCount a := by
    apply Measure.ext_of_singleton
    intro k
    simp only [coldReferenceCount, cartesianCoherentCountMixture_apply]
    apply lintegral_congr
    intro z
    unfold coherentCountWeight
    rw [show cartesianCutVolume (localHalfOpenCube 0 a) = cartesianCutVolume (localClosedCube 0 a) from
      restrict_localHalfOpenCube_eq 0 a]
  exact tendsto_canonicalSubperiodTerminalCountDeviation_zeroCube b v T hZ hDensity ha haL
    (coldReferenceCount a) hC.2.1 (fun k ↦ by simpa only [hEq] using hLaw k)

set_option maxHeartbeats 850000 in
/-- Fixed-width strict bounds control the physical count
uniformly over a compact interval of large terminal widths. -/
theorem eventually_canonicalSubperiodTerminalCountDeviation_uniformWidth
    {ι : Type*} {F : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ᶠ i in F, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hDensity : Tendsto (fun i ↦ (b i).density) F (𝓝 1))
    (hSide : Tendsto (fun i ↦ (b i).side.val) F atTop)
    {A D ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (hFixed : ∀ a ∈ Icc A D, ∀ᶠ i in F,
      canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i) (zeroTorusTerminalCube (b i).side a) 1 < ε / 2) :
    ∀ᶠ i in F, ∀ a ∈ Icc A D, canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i)
      (zeroTorusTerminalCube (b i).side a) 1 ≤ ε := by
  let S := (fun x : ℝ ↦ x ^ 3) '' Icc A D
  let η := ε * A ^ 3 / 8
  have hη : 0 < η := by dsimp only [η]; positivity
  have hCompact : IsCompact S := isCompact_Icc.image ((continuous_id : Continuous (id : ℝ → ℝ)).pow 3)
  have hSmall := hCompact.finite_cover_balls hη
  obtain ⟨C, hC, hFinite, hCover⟩ := hSmall
  let _ : Fintype C := hFinite.fintype
  choose width hWidth hVolume using fun c : C ↦ (show c.val ∈ S from hC c.property)
  let deviation (i : ι) (a : ℝ) := canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i)
    (zeroTorusTerminalCube (b i).side a) 1
  have hCenter (c : C) : ∀ᶠ i in F, deviation i (width c) < ε / 2 := hFixed (width c) (hWidth c)
  filter_upwards [eventually_all.2 hCenter, hSide.eventually_ge_atTop D, hZ,
    hDensity.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))]
    with i hi hSideI hZI hDen a ha
  have hMem : a ^ 3 ∈ S := mem_image_of_mem _ ha
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hCover hMem)
  obtain ⟨hcC, hcBall⟩ := mem_iUnion.mp hc
  let c' : C := ⟨c, hcC⟩
  have hVolClose : |a ^ 3 - width c' ^ 3| < η := by
    have hcVol : width c' ^ 3 = c := hVolume c'
    rw [hcVol]
    simpa only [Real.dist_eq] using Metric.mem_ball.mp hcBall
  have hCompare (x y : ℝ) (hx : x ∈ Icc A D) (hy : y ∈ Icc A D) (hxy : x ≤ y)
      (hNear : y ^ 3 - x ^ 3 ≤ η) : |deviation i x - deviation i y| ≤ ε / 2 := by
    have hu : 0 < x := hA.trans_le hx.1
    have hv : 0 < y := hA.trans_le hy.1
    have hdiff : 0 ≤ y ^ 3 - x ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hu.le hxy 3)
    have hDen₀ : 0 ≤ (b i).density := div_nonneg (Nat.cast_nonneg _) (b i).volume_pos.le
    have hvA := pow_le_pow_left₀ hA.le hy.1 3
    calc
      _ ≤ 2 * (b i).density * ((y ^ 3 - x ^ 3) / y ^ 3) :=
        abs_canonicalSubperiodTerminalCountDeviation_zeroCube_sub_le (b i) (v i) (T i)
          hZI hu hxy (hy.2.trans hSideI) 1
      _ ≤ 4 * (η / A ^ 3) := by
        refine mul_le_mul (by linarith only [hDen.le]) ?_ (div_nonneg hdiff (pow_pos hv _).le) (by norm_num)
        exact (div_le_div_of_nonneg_right hNear (pow_pos hv _).le).trans
          (div_le_div_of_nonneg_left hη.le (pow_pos hA _) hvA)
      _ = ε / 2 := by dsimp only [η]; field_simp [(pow_pos hA 3).ne']; ring
  have hDistance : |deviation i a - deviation i (width c')| ≤ ε / 2 := by
    rcases le_total a (width c') with hac | hca
    · refine hCompare a (width c') ha (hWidth c') hac ?_
      rw [← neg_sub]
      exact (neg_le_abs _).trans hVolClose.le
    · rw [abs_sub_comm]
      exact hCompare (width c') a (hWidth c') ha hca ((le_abs_self _).trans hVolClose.le)
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hDistance)).trans (by linarith only [hi c'])

set_option maxHeartbeats 850000 in
/-- Fixed-window number-law convergence controls the physical count
uniformly over a compact interval of large terminal widths. -/
theorem eventually_canonicalSubperiodTerminalCountDeviation_cold_uniformWidth
    {ι : Type*} {F : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ᶠ i in F, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (hDensity : Tendsto (fun i ↦ (b i).density) F (𝓝 1))
    (hSide : Tendsto (fun i ↦ (b i).side.val) F atTop)
    {A D ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (hLarge : Real.sqrt (1 / A ^ 3) < ε / 2)
    (hLaw : ∀ a ∈ Icc A D, ∀ k : ℕ, Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' cartesianTerminalCube a)).real {k}) F
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 a) (condensatePhaseLaw 1)
        (fun (z : ℂ) _ ↦ z)).real {k}))) :
    ∀ᶠ i in F, ∀ a ∈ Icc A D, canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i)
      (zeroTorusTerminalCube (b i).side a) 1 ≤ ε := by
  refine eventually_canonicalSubperiodTerminalCountDeviation_uniformWidth b v T hZ hDensity hSide hA hε ?_
  intro a ha
  have ha₀ := hA.trans_le ha.1
  have hL := tendsto_canonicalSubperiodTerminalCountDeviation_zeroCube_cold b v T hZ hDensity ha₀
    (hSide.eventually_gt_atTop a) (hLaw a ha)
  have hBound := one_div_le_one_div_of_le (pow_pos hA 3) (pow_le_pow_left₀ hA.le ha.1 3)
  exact (tendsto_order.1 hL).2 _ ((coldReferenceDeviation_le _ ha₀).trans_lt
    ((Real.sqrt_le_sqrt hBound).trans_lt hLarge))

/-- The physical count deviation on a terminal cube agrees with its
zero-based translate, with the same normalization. -/
theorem canonicalSubperiodTerminalCountDeviation_terminalCube_eq_zero
    (b : Box) (v : Interaction) (T : Temperature) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i : Fin 3 → Fin m) (k : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hwHalf : w < 1 / 2)
    (hFit : torusTerminalCubeWidth b.side m n w ≤ b.side.val) (target : ℝ) :
    canonicalSubperiodTerminalCountDeviation b v T (torusTerminalCube b.side i w k) target =
    canonicalSubperiodTerminalCountDeviation b v T
      (zeroTorusTerminalCube b.side (torusTerminalCubeWidth b.side m n w)) target := by
  let a := torusTerminalCubeWidth b.side m n w
  have ha : 0 < a := torusTerminalCubeWidth_pos b.side hm hn hwHalf
  have hVol : (volume : Measure (Torus b.side)).real (torusTerminalCube b.side i w k) = a ^ 3 := by
    rw [Measure.real, volume_torusTerminalCube b.side hm hn i k hw hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  have hVol' := volumeReal_zeroTorusTerminalCube ha.le hFit
  obtain ⟨z, hz⟩ := torusTerminalCube_eq_image_zero b.side hm hn i k hw hwHalf
  have hLaw : canonicalTerminalNumberLaw b v T (torusTerminalCube b.side i w k) =
      canonicalTerminalNumberLaw b v T (zeroTorusTerminalCube b.side a) := by
    rw [hz, canonicalTerminalNumberLaw_image_add b v T z (measurableSet_zeroTorusTerminalCube _ _)]
  change canonicalSubperiodTerminalCountDeviation b v T (torusTerminalCube b.side i w k) target =
    canonicalSubperiodTerminalCountDeviation b v T (zeroTorusTerminalCube b.side a) target
  simp only [canonicalSubperiodTerminalCountDeviation, hVol, hVol',
    integral_abs_canonicalTerminalTotalCount_eq_numberLaw b v T (measurableSet_torusTerminalCube _ _ _ _),
    integral_abs_canonicalTerminalTotalCount_eq_numberLaw b v T (measurableSet_zeroTorusTerminalCube _ _), hLaw]

set_option maxHeartbeats 1000000 in
/-- Cold convergence of the fixed physical occupation laws supplies the
population error on all the subdivisions used by the ordered rectangle
comparison. The thermodynamic limit precedes the dilute limit. -/
theorem eventually_canonicalSubperiodTerminalCountDeviation_cold_on_roundedMeshes
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (base : ℕ) {t₀ ε : ℝ}
    (ht₀ : 0 < t₀) (hwHalf : t₀ ^ (1 / 4 : ℝ) < 1 / 2) (hε : 0 < ε)
    (hLaw : ∀ a > 0, ∀ k : ℕ, Tendsto (fun p : ℕ × Box ↦
      let b := scaledBox (hρ p.1) p.2
      (canonicalTerminalNumberLaw b (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1))
        (localTorusPositionLift b.side ⁻¹' cartesianTerminalCube a)).real {k}) (volumeThenDilute atTop ρ)
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 a) (condensatePhaseLaw 1)
        (fun (z : ℂ) _ ↦ z)).real {k}))) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      ∀ {m n : ℕ}, 0 < m → 0 < n →
      let R := torusMeshWidth b.side m
      let w := t₀ ^ (1 / 4 : ℝ)
      let width := torusTerminalCubeWidth b.side m n w
      R ∈ Ico nominal ((base : ℝ) * nominal) → (t₀ ^ 2 * R / 4) ^ 3 ≤ width ^ 3 →
      2 * width ≤ t₀ ^ 2 * R →
      ∀ (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n),
        canonicalSubperiodTerminalCountDeviation b (v.densityDilation (hρ i)) (densityDilationTemperature (hρ i) (T i))
          (torusTerminalCube b.side site w cell) 1 ≤ ε := by
  let A (nominal : ℝ) := t₀ ^ 2 * nominal / 4
  let D (nominal : ℝ) := t₀ ^ 2 * ((base : ℝ) * nominal) / 2
  have hA : Tendsto A atTop atTop := by
    have h := (tendsto_const_mul_atTop_of_pos (by positivity : 0 < t₀ ^ 2 / 4)).2 tendsto_id
    exact h.congr fun x ↦ by dsimp only [A, id]; ring
  have hSmall : Tendsto (fun x ↦ Real.sqrt (1 / A x ^ 3)) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hA)
    simpa only [Function.comp_def, one_div, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hInv
  let b (p : ℕ × Box) := scaledBox (hρ p.1) p.2
  let f (p : ℕ × Box) := v.densityDilation (hρ p.1)
  let τ (p : ℕ × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  have hL := tendsto_scaledBox_side_volumeThenDilute atTop ρ hρ
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hSmall).2 _ (half_pos hε)] with nominal hNominal hLimit
  have hA₀ : 0 < A nominal := by dsimp only [A]; positivity
  have hUniform := eventually_canonicalSubperiodTerminalCountDeviation_cold_uniformWidth b f τ
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
    (tendsto_scaledBox_density_volumeThenDilute atTop ρ hρ) hL hA₀ hε hLimit
    (fun a ha k ↦ hLaw a (hA₀.trans_le ha.1) k) (D := D nominal)
  have hBox := hL.eventually_ge_atTop (D nominal)
  filter_upwards [(eventually_volumeThenDilute ρ).1 hUniform, (eventually_volumeThenDilute ρ).1 hBox] with i hi hSide
  filter_upwards [hi, hSide] with box hp hFit
  intro b' m n hm hn R w width hR hWidth₀ hWidth₁ site cell
  have hw₀ : 0 ≤ w := Real.rpow_nonneg ht₀.le _
  have hwidth : 0 < width := torusTerminalCubeWidth_pos b'.side hm hn hwHalf
  have hR₀ : 0 ≤ R := hNominal.le.trans hR.1
  have hBound₀ : A nominal ≤ width := by
    have hLo := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR.1 (sq_nonneg t₀))
      (by norm_num : (0 : ℝ) ≤ 4)
    exact hLo.trans ((pow_le_pow_iff_left₀ (div_nonneg (mul_nonneg (sq_nonneg t₀) hR₀) (by norm_num))
      hwidth.le (by decide : (3 : ℕ) ≠ 0)).1 hWidth₀)
  have hBound₁ : width ≤ D nominal := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact (by linear_combination hWidth₁ : width * 2 ≤ t₀ ^ 2 * R).trans
      (mul_le_mul_of_nonneg_left hR.2.le (sq_nonneg t₀))
  rw [canonicalSubperiodTerminalCountDeviation_terminalCube_eq_zero _ _ _ hm hn site cell hw₀ hwHalf
    (hBound₁.trans hFit) 1]
  exact hp width ⟨hBound₀, hBound₁⟩

end
end BoseEinstein
