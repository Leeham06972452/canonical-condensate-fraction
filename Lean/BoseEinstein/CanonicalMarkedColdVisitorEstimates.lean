import BoseEinstein.CanonicalMarkedColdPrefix
import BoseEinstein.CanonicalMarkedIrregularityLimit

/-! # Physical visitor and lifted irregularity bounds on the cold cut -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open private meshVisitorWeight from BoseEinstein.CanonicalMarkedJointVisitorCap
open private sum_testedMeshVisitorWeight_eq from BoseEinstein.CanonicalMarkedJointIrregularity

noncomputable section

/-- Both short elementary pieces that visit a given ball and satisfy a
projected test. Counts include each qualifying label of each half. -/
def canonicalMarkedColdTestedVisitorCount (b : Box) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (E : Set (ConfigurationPath 1 b.side))
    (R : ℝ) (z : Torus b.side) (p : CanonicalLoopSample b × (Fin b.particles → Bool)) : ℕ :=
  let count (j : Bool) := (canonicalHalfTestedLabels b (E ∩ {ω | pathVisitsBall b.side R z 0 ω})
    (canonicalMarkedColdArm b T s hs hShort j p)).card
  count false + count true

theorem canonicalMarkedColdTestedVisitorCounts_tail_le (b : Box) (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) (C : ℝ≥0∞)
    (hDom : ∀ k, canonicalHalfFactorialPathMeasure b v T k ≤ C ^ k • freePathLaw k b.side (T.val⁻¹ / 2))
    {m : ℕ} (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side)
    (R : ℝ) (q : ℕ) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) {E : Set (ConfigurationPath 1 b.side)}
    (hE : MeasurableSet E) {Y : ℝ} (hY : 0 ≤ Y)
    (hMoment : C * (∫⁻ ω, ENNReal.ofReal (Real.exp (testedMeshVisitorWeight S center R q η E ω) - 1)
      ∂freePathLaw 1 b.side s) ≤ ENNReal.ofReal Y) :
    canonicalMarkedLoopMeasure b v T α
      {p | ∀ i ∈ S, k ≤ canonicalMarkedColdTestedVisitorCount b T s hs hShort E R (center i) p} ≤
      2 * ENNReal.ofReal (Real.exp (Y - (S.card : ℝ) *
        (η * (k : ℝ) / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  let d := (2 * q + 1) ^ 3
  let F := testedMeshVisitorWeight S center R q η E
  let x := (S.card : ℝ) * (η * (k : ℝ) / (2 * (d : ℝ)))
  let μ := canonicalMarkedLoopMeasure b v T α
  let U := canonicalMarkedSwapBranches b
  let score := fun p ↦ ∑ i, F (MarkedSegment.singleSegment (canonicalMarkedColdArm b T s hs hShort false p) i)
  let H := {p | x ≤ score p}
  have hMarkov : μ H ≤ ENNReal.ofReal (Real.exp (Y - x)) :=
    canonicalMarkedColdArm_sumTail_le b v T α s hs hShort C
      (measurable_testedMeshVisitorWeight S center R q η hE) (testedMeshVisitorWeight_nonneg S center R q hη E)
      hDom hY hMoment x
  have hH : MeasurableSet H := measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_testedMeshVisitorWeight S center R q η hE).comp
      ((continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable.comp
        (measurable_canonicalMarkedColdArm b T s hs hShort false)))
  have hSub : {p | ∀ i ∈ S, k ≤ canonicalMarkedColdTestedVisitorCount b T s hs hShort E R (center i) p} ⊆
      H ∪ U ⁻¹' H := by
    intro p hp
    let count (i : GoodSiteRouting.Child m) (j : Bool) : ℝ :=
      ((canonicalHalfTestedLabels b (E ∩ {ζ | pathVisitsBall b.side R (center i) 0 ζ})
        (canonicalMarkedColdArm b T s hs hShort j p)).card : ℝ)
    have hSum : (S.card : ℝ) * k ≤ (∑ i ∈ S, count i false) + ∑ i ∈ S, count i true := by
      rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi ↦ by
        dsimp only [count]
        exact_mod_cast (show k ≤ canonicalMarkedColdTestedVisitorCount b T s hs hShort E R (center i) p from hp i hi)
    have hd : 0 < (d : ℝ) := by positivity
    have hScore₀ : score p = (η / (d : ℝ)) * ∑ i ∈ S, count i false :=
      sum_testedMeshVisitorWeight_eq S center R q η E (canonicalMarkedColdArm b T s hs hShort false p)
    have hScore₁ : score (U p) = (η / (d : ℝ)) * ∑ i ∈ S, count i true := by
      dsimp only [score, F, U]
      rw [sum_testedMeshVisitorWeight_eq, canonicalMarkedColdArm_swap]
    have hAll : x + x ≤ score p + score (U p) := by
      have hx : x + x = (η / (d : ℝ)) * ((S.card : ℝ) * k) := by dsimp only [x]; field_simp; ring
      rw [hx, hScore₀, hScore₁, ← mul_add]
      exact mul_le_mul_of_nonneg_left hSum (div_nonneg hη hd.le)
    by_contra! hNo
    have h₀ : score p < x := lt_of_not_ge (fun h ↦ hNo (Or.inl h))
    have h₁ : score (U p) < x := lt_of_not_ge (fun h ↦ hNo (Or.inr h))
    exact (add_lt_add h₀ h₁).not_ge hAll
  have hPres := measurePreserving_canonicalMarkedSwapBranches b v T α
  calc
    _ ≤ μ (H ∪ U ⁻¹' H) := measure_mono hSub
    _ ≤ μ H + μ (U ⁻¹' H) := measure_union_le _ _
    _ = μ H + μ H := by rw [show μ (U ⁻¹' H) = μ H from hPres.measure_preimage hH.nullMeasurableSet]
    _ ≤ _ := by rw [two_mul]; exact add_le_add hMarkov hMarkov

/-- Joint visitor cap for the two actual short pieces of a cold cut.
The constant may depend on the parent temperature but is uniform in the
volume, the marking variables, and the tested site list. -/
theorem exists_uniform_canonicalMarkedHardSphere_coldVisitorCap_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side),
      (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m → ∀ k : ℕ,
      canonicalMarkedLoopMeasure b (.hardSphere a) T α
        {p | ∀ i ∈ S, k ≤ canonicalMarkedColdTestedVisitorCount b T s hs hShort univ R (center i) p} ≤
        2 * ENNReal.ofReal (Real.exp ((S.card : ℝ) * (A * (1 + R) ^ 3 -
          (k : ℝ) / (4 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  obtain ⟨C, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeMeshVisitorWeight_le hs
  let A := (ENNReal.ofReal C * K).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hAK : ENNReal.ofReal A = ENNReal.ofReal C * K :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
  refine ⟨A, hA, fun b haL hL hDensity α m hm S center hHome q R hR hRadius k ↦ ?_⟩
  let F := testedMeshVisitorWeight S center R q (1 / 2) univ
  let Y := (S.card : ℝ) * (A * (1 + R) ^ 3)
  have hF : F = meshVisitorWeight S center R q := by
    funext ω
    simp only [F, testedMeshVisitorWeight, indicator_univ, meshVisitorWeight]
    have hd : 0 < (↑((2 * q + 1) ^ 3 : ℕ) : ℝ) := by positivity
    field_simp
  have hTilt : ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side s) ≤
      ENNReal.ofReal Y := by
    rw [hF]
    refine (mul_le_mul' le_rfl (hFree b.side hm S center hHome q hR hRadius)).trans_eq ?_
    rw [show Y = (S.card : ℝ) * (A * (1 + R) ^ 3) from rfl,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA, ENNReal.ofReal_natCast, hAK]
    ac_rfl
  refine (canonicalMarkedColdTestedVisitorCounts_tail_le b (.hardSphere a) T α s hs hShort (ENNReal.ofReal C)
    (hDom b haL hL hDensity) S center R q k (by norm_num : (0 : ℝ) ≤ 1 / 2) MeasurableSet.univ
    (by dsimp only [Y]; positivity : 0 ≤ Y) hTilt).trans_eq ?_
  congr 3
  dsimp only [Y]
  ring

/-- Every tested ball sees a visitor whose actual short-arm lift fails
one of the physical regularity scales. -/
def canonicalMarkedColdAllLiftIrregularVisits (b : Box) (T : Temperature) (s : ℝ)
    (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) {m : ℕ}
    (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side) (R u : ℝ) :
    Set (CanonicalLoopSample b × (Fin b.particles → Bool)) :=
  {p | ∀ i ∈ S, ∃ j : Bool, ∃ a : Fin b.particles,
    pathVisitsBall b.side R (center i) 0 (MarkedSegment.singleSegment (canonicalMarkedColdArm b T s hs hShort j p) a) ∧
      goodSiteLiftIrregular s u (canonicalMarkedColdArmLift b T s hs hShort j p a)}

/-- Joint irregular-visitor tail at the duration of the actual cold arm.
The bound uses the two physical short-arm Gaussian exponents. Its
factorial prefactor is inherited from the full-period temperature. -/
theorem exists_uniform_canonicalMarkedHardSphere_coldLiftIrregularVisits_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val → (b.particles : ℝ) ≤ D * b.volume →
      ∀ (α : Icc (0 : ℝ) 1) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus b.side),
      (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R u : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m → 0 < u →
      (∀ j, goodSiteOscillationTime u j ≤ s) → (∀ j, goodSiteOscillationCutoff u j < b.side.val / 2) →
      canonicalMarkedLoopMeasure b (.hardSphere a) T α
        (canonicalMarkedColdAllLiftIrregularVisits b T s hs hShort S center R u) ≤
        2 * ENNReal.ofReal (Real.exp ((S.card : ℝ) * (A * (4 * Real.pi * (R + 3) ^ 3) *
          ((goodSiteIrregularWienerBound s u c N) ^ (1 / 2 : ℝ)).toReal -
          η / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  obtain ⟨C, _, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  obtain ⟨c, hc, N, hN, hWiener⟩ := exists_goodSiteProjectedIrregular_wiener_bound
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeTestedMeshVisitorWeight_le hs hη
  let A := (ENNReal.ofReal C * K).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hAK : ENNReal.ofReal A = ENNReal.ofReal C * K :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
  refine ⟨c, hc, N, hN, A, hA, fun b hSide hL hDensity α m hm S center hHome q R u hR hRadius hu hTime hCutoff ↦ ?_⟩
  let E := goodSiteProjectedIrregular b.side s u
  let O := {w | freeTrajectory 1 b.side s w 0 ∈ E}
  let F := testedMeshVisitorWeight S center R q η E
  let B := (goodSiteIrregularWienerBound s u c N) ^ (1 / 2 : ℝ)
  let Y := (S.card : ℝ) * (A * (4 * Real.pi * (R + 3) ^ 3) * B.toReal)
  have hE : MeasurableSet E := measurableSet_goodSiteProjectedIrregular _ _ _
  have hO : MeasurableSet O := hE.preimage ((freeTrajectory_continuous 1 b.side s).measurable.comp
    (measurable_id.prodMk measurable_const))
  have hNoise : (coordinateWiener 1) O ^ (1 / 2 : ℝ) ≤ B :=
    ENNReal.rpow_le_rpow (hWiener b.side hs hu hTime) (by norm_num)
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (goodSiteIrregularWienerBound_ne_top s u c hN)
  have hTilt : ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side s) ≤
      ENNReal.ofReal Y := by
    have hMoment := hFree b.side hm S center hHome q hR hRadius hE hO
      (fun w X h ↦ (goodSiteProjectedIrregular_freeTrajectory_iff b.side s u w X).mp h)
    refine (mul_le_mul' le_rfl (hMoment.trans (mul_le_mul' le_rfl hNoise))).trans_eq ?_
    have hY : ENNReal.ofReal Y = (S.card : ℝ≥0∞) *
        (ENNReal.ofReal C * K * ENNReal.ofReal (4 * Real.pi * (R + 3) ^ 3) * B) := by
      dsimp only [Y]
      rw [ENNReal.ofReal_mul (show 0 ≤ (S.card : ℝ) by positivity),
        ENNReal.ofReal_mul (show 0 ≤ A * (4 * Real.pi * (R + 3) ^ 3) by positivity), ENNReal.ofReal_mul hA,
        ENNReal.ofReal_natCast, hAK, ENNReal.ofReal_toReal hB]
    rw [hY]
    ac_rfl
  have hSub : canonicalMarkedColdAllLiftIrregularVisits b T s hs hShort S center R u ⊆
      {p | ∀ i ∈ S, 1 ≤ canonicalMarkedColdTestedVisitorCount b T s hs hShort E R (center i) p} := by
    intro p hp i hi
    obtain ⟨j, a, hVisit, hBad⟩ := hp i hi
    have hBad' := goodSiteLiftIrregular_mem_projected hs hu hTime hCutoff
      (isPathLift_canonicalMarkedColdArmLift b T s hs hShort j p a) hBad
    have hMem : a ∈ canonicalHalfTestedLabels b (E ∩ {ζ | pathVisitsBall b.side R (center i) 0 ζ})
        (canonicalMarkedColdArm b T s hs hShort j p) := by
      simp only [canonicalHalfTestedLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hBad', hVisit⟩
    have hPos := Finset.card_pos.mpr ⟨a, hMem⟩
    cases j
    · exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hPos (Nat.le_add_right _ _))
    · exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hPos (Nat.le_add_left _ _))
  refine (measure_mono hSub).trans ((canonicalMarkedColdTestedVisitorCounts_tail_le b (.hardSphere a) T α
    s hs hShort (ENNReal.ofReal C) (hDom b hSide hL hDensity) S center R q 1 hη hE
    (by dsimp only [Y]; positivity : 0 ≤ Y) hTilt).trans_eq ?_)
  congr 3
  dsimp only [Y, B]
  push_cast
  ring

end
end BoseEinstein
