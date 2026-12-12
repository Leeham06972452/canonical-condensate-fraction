import BoseEinstein.CanonicalMarkedWeightedIrregularCover
import BoseEinstein.CanonicalMarkedWholePeriodVisitorCap

/-! # Joint lifted irregular visits under the marked canonical law -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical

noncomputable section

/-- The explicit Wiener bound on the exceptional paths at the two
regularity scales. -/
def goodSiteIrregularWienerBound (t u c : ℝ) (M : ℝ≥0∞) : ℝ≥0∞ :=
  (⌊t / goodSiteOscillationTime u false⌋₊ : ℝ≥0∞) *
    (3 * M * ENNReal.ofReal (Real.exp (-c * (u ^ (-(1 / 8) : ℝ) / 1036800)))) +
  (⌊t / goodSiteOscillationTime u true⌋₊ : ℝ≥0∞) *
    (3 * M * ENNReal.ofReal (Real.exp (-c * (u ^ (-(3 / 20) : ℝ) / 10368))))

theorem goodSiteIrregularWienerBound_ne_top (t u c : ℝ) {M : ℝ≥0∞} (hM : M ≠ ∞) :
    goodSiteIrregularWienerBound t u c M ≠ ∞ := by
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top)⟩

/-- The projected observable equivalent to the lifted test at cutoffs
below half the side. Each fixed interval contributes an open set. -/
def goodSiteExactProjectedIrregular (L : SideLength) (t u : ℝ) : Set (ConfigurationPath 1 L) :=
  ⋃ (j : Bool) (a : Time) (b : Time) (_h : t * |(a : ℝ) - (b : ℝ)| ≤ goodSiteOscillationTime u j),
    {ω | goodSiteOscillationCutoff u j < intervalDiameter a b ω}

theorem measurableSet_goodSiteExactProjectedIrregular (L : SideLength) (t u : ℝ) :
    MeasurableSet (goodSiteExactProjectedIrregular L t u) := by
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦
    isOpen_lt continuous_const (intervalDiameter_continuous L a b)

theorem goodSiteLiftIrregular_iff_exactProjected {L : SideLength} {t u : ℝ}
    (hSide : ∀ j, goodSiteOscillationCutoff u j < L.val / 2)
    {ω : ConfigurationPath 1 L} {ζ : EuclideanPath} (hLift : IsPathLift ω ζ) :
    goodSiteLiftIrregular t u ζ ↔ ω ∈ goodSiteExactProjectedIrregular L t u := by
  simp only [goodSiteLiftIrregular, goodSiteExactProjectedIrregular, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨j, a, b, hgap, hbad⟩
    exact ⟨j, a, b, hgap, lt_of_not_ge (fun hp ↦ hbad.not_ge
      ((interval_small_iff_lifted_small hLift a b (hSide j)).mp hp))⟩
  · rintro ⟨j, a, b, hgap, hbad⟩
    exact ⟨j, a, b, hgap, lt_of_not_ge (fun hp ↦ hbad.not_ge
      ((interval_small_iff_lifted_small hLift a b (hSide j)).mpr hp))⟩

/-- Every tested ball has a visiting elementary piece which fails the
Euclidean regularity test on its actual continuous lift. -/
def canonicalMarkedAllLiftIrregularVisits (b : Box) (T : Temperature) {m : ℕ}
    (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side) (R u : ℝ) :
    Set (CanonicalLoopSample b × (Fin b.particles → Bool)) :=
  {p | ∀ i ∈ S, ∃ j : Bool, ∃ a : Fin b.particles,
    pathVisitsBall b.side R (center i) 0 (MarkedSegment.singleSegment (canonicalLoopHalfPath b T j p.1) a) ∧
      goodSiteLiftIrregular (T.val⁻¹ / 2) u (canonicalLoopHalfLift b T j p.1 a)}

theorem measurableSet_canonicalMarkedAllLiftIrregularVisits (b : Box) (T : Temperature) {m : ℕ}
    (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side) (R u : ℝ)
    (hSide : ∀ j, goodSiteOscillationCutoff u j < b.side.val / 2) :
    MeasurableSet (canonicalMarkedAllLiftIrregularVisits b T S center R u) := by
  simp only [canonicalMarkedAllLiftIrregularVisits, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun a ↦ ?_
  let f := fun p : CanonicalLoopSample b × (Fin b.particles → Bool) ↦
    MarkedSegment.singleSegment (canonicalLoopHalfPath b T j p.1) a
  have hf : Measurable f := (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ a)).measurable.comp
    ((measurable_canonicalLoopHalfPath b T j).comp measurable_fst)
  have hEq : {p : CanonicalLoopSample b × (Fin b.particles → Bool) |
      pathVisitsBall b.side R (center i) 0 (f p) ∧ goodSiteLiftIrregular (T.val⁻¹ / 2) u
        (canonicalLoopHalfLift b T j p.1 a)} = f ⁻¹'
        ({ω | pathVisitsBall b.side R (center i) 0 ω} ∩ goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) u) := by
    ext p
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_right (fun _ ↦ goodSiteLiftIrregular_iff_exactProjected hSide
      (isPathLift_canonicalLoopHalfLift b T j p.1 a))
  rw [hEq]
  exact hf ((pathVisitsBall_isClosed b.side R (center i) (0 : Fin 1)).measurableSet.inter
    (measurableSet_goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) u))

private theorem sum_testedMeshVisitorWeight_eq {b : Box} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus b.side) (R : ℝ) (q : ℕ) (η : ℝ)
    (E : Set (ConfigurationPath 1 b.side)) (ω : ConfigurationPath b.particles b.side) :
    (∑ a, testedMeshVisitorWeight S center R q η E (MarkedSegment.singleSegment ω a)) =
      (η / (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)) * ∑ i ∈ S,
        ((canonicalHalfTestedLabels b (E ∩ {ζ | pathVisitsBall b.side R (center i) 0 ζ}) ω).card : ℝ) := by
  rw [Finset.mul_sum]
  simp only [canonicalHalfTestedLabels, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : MarkedSegment.singleSegment ω a ∈ E
  · rw [testedMeshVisitorWeight, indicator_of_mem h]
    simp only [canonicalPathVisitedSites, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, h, true_and, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  · rw [testedMeshVisitorWeight, indicator_of_notMem h]
    simp [h]

/-- At fixed positive temperature, the chance that every tested ball
has an actual irregular visiting piece is bounded by a joint exponential
tail. The free contribution carries the explicit Wiener exceptional mass.
The exponential tilt can be chosen arbitrarily before letting `u` decrease. -/
theorem exists_uniform_canonicalMarkedHardSphere_liftIrregularVisits_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val → (b.particles : ℝ) ≤ D * b.volume →
      ∀ (α : Icc (0 : ℝ) 1) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side),
      (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R u : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m → 0 < u →
      (∀ j, goodSiteOscillationTime u j ≤ T.val⁻¹ / 2) → (∀ j, goodSiteOscillationCutoff u j < b.side.val / 2) →
      canonicalMarkedLoopMeasure b (.hardSphere a) T α (canonicalMarkedAllLiftIrregularVisits b T S center R u) ≤
        2 * ENNReal.ofReal (Real.exp ((S.card : ℝ) * (A * (4 * Real.pi * (R + 3) ^ 3) *
          ((goodSiteIrregularWienerBound (T.val⁻¹ / 2) u c N) ^ (1 / 2 : ℝ)).toReal -
          η / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  obtain ⟨C, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  obtain ⟨c, hc, N, hN, hWiener⟩ := exists_goodSiteProjectedIrregular_wiener_bound
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeTestedMeshVisitorWeight_le ht hη
  let A := (ENNReal.ofReal C * K).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hAK : ENNReal.ofReal A = ENNReal.ofReal C * K :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
  refine ⟨c, hc, N, hN, A, hA, fun b hSide hL hDensity α m hm S center hHome q R u hR hRadius hu hTime hCutoff ↦ ?_⟩
  let d := (2 * q + 1) ^ 3
  let E := goodSiteProjectedIrregular b.side t u
  let O := {w | freeTrajectory 1 b.side t w 0 ∈ E}
  let F := testedMeshVisitorWeight S center R q η E
  let B := (goodSiteIrregularWienerBound t u c N) ^ (1 / 2 : ℝ)
  let Y := (S.card : ℝ) * (A * (4 * Real.pi * (R + 3) ^ 3) * B.toReal)
  let x := (S.card : ℝ) * (η / (2 * (d : ℝ)))
  let μ := canonicalMarkedLoopMeasure b (.hardSphere a) T α
  let U := canonicalMarkedSwapBranches b
  let score := fun p ↦ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedFirstHalf b T p) i)
  let H := {p | x ≤ score p}
  have hE : MeasurableSet E := measurableSet_goodSiteProjectedIrregular _ _ _
  have hO : MeasurableSet O := hE.preimage ((freeTrajectory_continuous 1 b.side t).measurable.comp
    (measurable_id.prodMk measurable_const))
  have hNoise : (coordinateWiener 1) O ^ (1 / 2 : ℝ) ≤ B :=
    ENNReal.rpow_le_rpow (hWiener b.side ht hu hTime) (by norm_num)
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (goodSiteIrregularWienerBound_ne_top t u c hN)
  have hTilt : ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side t) ≤
      ENNReal.ofReal Y := by
    have hMoment := hFree b.side hm S center hHome q hR hRadius hE hO
      (fun w X h ↦ (goodSiteProjectedIrregular_freeTrajectory_iff b.side t u w X).mp h)
    refine (mul_le_mul' le_rfl (hMoment.trans (mul_le_mul' le_rfl hNoise))).trans_eq ?_
    have hY : ENNReal.ofReal Y = (S.card : ℝ≥0∞) *
        (ENNReal.ofReal C * K * ENNReal.ofReal (4 * Real.pi * (R + 3) ^ 3) * B) := by
      dsimp only [Y]
      rw [ENNReal.ofReal_mul (show 0 ≤ (S.card : ℝ) by positivity),
        ENNReal.ofReal_mul (show 0 ≤ A * (4 * Real.pi * (R + 3) ^ 3) by positivity), ENNReal.ofReal_mul hA,
        ENNReal.ofReal_natCast, hAK, ENNReal.ofReal_toReal hB]
    rw [hY]
    ac_rfl
  have hMarkov : μ H ≤ ENNReal.ofReal (Real.exp (Y - x)) :=
    canonicalMarkedHalfPath_sumTail_le b (.hardSphere a) T α (ENNReal.ofReal C)
      (measurable_testedMeshVisitorWeight S center R q η hE)
      (testedMeshVisitorWeight_nonneg S center R q hη E) (hDom b hSide hL hDensity)
      (by dsimp [Y]; positivity : 0 ≤ Y) hTilt x
  have hH : MeasurableSet H := measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_testedMeshVisitorWeight S center R q η hE).comp
      ((continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable.comp
        (measurable_canonicalMarkedFirstHalf b T)))
  have hSub : canonicalMarkedAllLiftIrregularVisits b T S center R u ⊆ H ∪ U ⁻¹' H := by
    intro p hp
    let Csite (i : GoodSiteRouting.Child m) (j : Bool) : ℝ :=
      ((canonicalHalfTestedLabels b (E ∩ {ζ | pathVisitsBall b.side R (center i) 0 ζ})
        (canonicalLoopHalfPath b T j p.1)).card : ℝ)
    have hLocal (i : GoodSiteRouting.Child m) (hi : i ∈ S) : 1 ≤ Csite i false + Csite i true := by
      obtain ⟨j, a, hVisit, hBad⟩ := hp i hi
      have hBad' := goodSiteLiftIrregular_mem_projected ht hu hTime hCutoff
        (isPathLift_canonicalLoopHalfLift b T j p.1 a) hBad
      have hMem : a ∈ canonicalHalfTestedLabels b (E ∩ {ζ | pathVisitsBall b.side R (center i) 0 ζ})
          (canonicalLoopHalfPath b T j p.1) := by
        simp only [canonicalHalfTestedLabels, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hBad', hVisit⟩
      have hOne : 1 ≤ Csite i j := by
        dsimp only [Csite]
        exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, hMem⟩))
      have hC (j : Bool) : 0 ≤ Csite i j := by dsimp only [Csite]; positivity
      cases j
      · linarith only [hOne, hC true]
      · linarith only [hOne, hC false]
    have hSum : (S.card : ℝ) ≤ (∑ i ∈ S, Csite i false) + ∑ i ∈ S, Csite i true := by
      rw [← Finset.sum_add_distrib]
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum hLocal
    have hd : 0 < (d : ℝ) := by positivity
    have hScore₀ : score p = (η / (d : ℝ)) * ∑ i ∈ S, Csite i false :=
      sum_testedMeshVisitorWeight_eq S center R q η E (canonicalMarkedFirstHalf b T p)
    have hScore₁ : score (U p) = (η / (d : ℝ)) * ∑ i ∈ S, Csite i true := by
      dsimp only [score, F]
      rw [sum_testedMeshVisitorWeight_eq, canonicalMarkedFirstHalf_swap]
    have hAll : x + x ≤ score p + score (U p) := by
      have hx : x + x = (η / (d : ℝ)) * S.card := by
        dsimp only [x]
        field_simp
        ring
      rw [hx, hScore₀, hScore₁, ← mul_add]
      exact mul_le_mul_of_nonneg_left hSum (div_nonneg hη hd.le)
    by_contra! hNo
    have h₀ : score p < x := lt_of_not_ge (fun h ↦ hNo (Or.inl h))
    have h₁ : score (U p) < x := lt_of_not_ge (fun h ↦ hNo (Or.inr h))
    exact (add_lt_add h₀ h₁).not_ge hAll
  have hPres := measurePreserving_canonicalMarkedSwapBranches b (.hardSphere a) T α
  calc
    _ ≤ μ (H ∪ U ⁻¹' H) := measure_mono hSub
    _ ≤ μ H + μ (U ⁻¹' H) := measure_union_le _ _
    _ = μ H + μ H := by rw [show μ (U ⁻¹' H) = μ H from hPres.measure_preimage hH.nullMeasurableSet]
    _ ≤ _ := by
      rw [two_mul, show Y - x = (S.card : ℝ) * (A * (4 * Real.pi * (R + 3) ^ 3) * B.toReal -
        η / (2 * (d : ℝ))) from by dsimp only [Y, x]; ring] at *
      exact add_le_add hMarkov hMarkov

end
end BoseEinstein
