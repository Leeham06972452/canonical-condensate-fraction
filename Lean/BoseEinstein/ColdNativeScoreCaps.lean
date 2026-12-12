import BoseEinstein.CanonicalSubperiodColdBalancedTails
import BoseEinstein.CanonicalSubperiodTerminalMesh
import BoseEinstein.SparseFieldTorusSmoothingMesh

/-! # Cold path score and cap choices on the native mesh -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.FreeVisits OAI.HardSphere.PathCutoff
open scoped ENNReal Classical Topology

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh
open private tendsto_goodSiteOscillationTime_zero from BoseEinstein.CanonicalMarkedIrregularityLimit

noncomputable section

/-- A fixed overlap parameter for the radius `200 * R` test on a mesh of width `R`. -/
def coldNativeSiteOverlap : ℕ := 407

theorem coldNativeSiteOverlap_geometry (L : SideLength) {m : ℕ}
    (hm : 0 < m) (hWidth : 1 ≤ torusMeshWidth L m) :
    (∀ i : Child m, torusMeshCenter L i ∈ torusMeshCell L i) ∧
      2 * (200 * torusMeshWidth L m + 3) < (coldNativeSiteOverlap : ℝ) * torusMeshWidth L m := by
  refine ⟨sparseMeshCenter_mem L hm, ?_⟩
  norm_num [coldNativeSiteOverlap]
  linarith

theorem coldNativeSiteOverlap_roundedGeometry {base : ℕ} (hBase : 0 < base)
    {side : SideLength} {period nominal : ℝ} (hNominal : 1 ≤ nominal)
    (mesh : RoundedCondensateMesh (base : ℝ) period nominal side.val) :
    (∀ i : Child mesh.siteCount, torusMeshCenter side i ∈ torusMeshCell side i) ∧
      2 * (200 * torusMeshWidth side mesh.siteCount + 3) <
        (coldNativeSiteOverlap : ℝ) * torusMeshWidth side mesh.siteCount :=
  coldNativeSiteOverlap_geometry side (mesh.siteCount_pos hBase)
    (hNominal.trans ((mesh.torusMeshWidth_siteCount hBase).symm ▸ mesh.fineSide_mem.1))

/-- The one-sided exponential moment with the actual canonical cold-arc density. -/
def coldNativeSiteScoreMoment (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (r R : ℝ)
    {m : ℕ} (S : Finset (Child m)) (η : ℝ) (E : Set (ConfigurationPath 1 b.side)) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b
    (testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η E) ω))
    ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)

local notation "D" => (Nat.cast ((2 * coldNativeSiteOverlap + 1) ^ 3 : ℕ) : ℝ)

private theorem two_mul_siteExp_le_of_le_log {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1)
    {y : ℝ} (hy : y ≤ Real.log (p.toReal / 2)) : 2 * ENNReal.ofReal (Real.exp y) ≤ p := by
  have hpTop : p ≠ ∞ := ne_top_of_le_ne_top (by simp) hp₁
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpTop
  calc
    _ ≤ 2 * ENNReal.ofReal (Real.exp (Real.log (p.toReal / 2))) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy))
    _ = p := by
      rw [Real.exp_log (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring,
        ENNReal.ofReal_toReal hpTop]

/-- One cap suffices for all meshes with the same per-site moment bound. -/
theorem exists_coldNativeVisitorCap (Y : ℝ) (p : ℝ≥0∞) (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ cap : ℕ, ∀ anchorCap visitorCap : ℕ, cap ≤ anchorCap → cap ≤ visitorCap →
      2 * ENNReal.ofReal (Real.exp (Y - (min anchorCap visitorCap + 1 : ℕ) / (2 * D))) ≤ p := by
  have hD : 0 < D := by positivity
  obtain ⟨cap, hCap⟩ := exists_nat_gt ((2 * D) * (Y - Real.log (p.toReal / 2)))
  refine ⟨cap, fun anchorCap visitorCap hA hV ↦ two_mul_siteExp_le_of_le_log hp hp₁ ?_⟩
  have hMin : (cap : ℝ) ≤ (min anchorCap visitorCap + 1 : ℕ) := by
    exact_mod_cast (le_min hA hV).trans (Nat.le_succ _)
  have hQuot : Y - Real.log (p.toReal / 2) ≤ (min anchorCap visitorCap + 1 : ℕ) / (2 * D) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le (hCap.le.trans hMin))
  linarith

/-- A fixed irregularity tilt can make the joint tail base as small as prescribed. -/
theorem exists_coldNativeIrregularTilt (Y : ℝ) (p : ℝ≥0∞) (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ η > (0 : ℝ), 2 * ENNReal.ofReal (Real.exp (Y - η / (2 * D))) ≤ p := by
  let x := Y - Real.log (p.toReal / 2)
  let η := 2 * D * (1 + max 0 x)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hD : 0 < 2 * D := by positivity
  refine ⟨η, hη, two_mul_siteExp_le_of_le_log hp hp₁ ?_⟩
  have hQuot : η / (2 * D) = 1 + max 0 x := by
    dsimp only [η]
    exact mul_div_cancel_left₀ _ hD.ne'
  have hMax := le_max_right (0 : ℝ) x
  rw [hQuot]
  linarith only [show Y - Real.log (p.toReal / 2) ≤ max 0 x from hMax]

/-- Summing the geometric coefficient bound costs at most `log 2` per tested site. -/
theorem coldNativeSiteScoreMoment_le_of_geometricCoefficients (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r R : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) (hS : S.Nonempty)
    {η : ℝ} (hη : 0 ≤ η) {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E) (Y : ℝ)
    (hCoeff : ∀ k ≤ b.particles, canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k
      (testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η E) ≤
        ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    coldNativeSiteScoreMoment b a T r R S η E ≤ ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y + Real.log 2))) := by
  have h := lintegral_canonicalColdArcDensity_expScore_le_of_geometricCoefficients b a T α r hr hShort
    (measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η hE)
    (testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap hη E)
    ((S.card : ℝ) * Y) hCoeff
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hCard : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  rw [mul_add]
  linarith only [le_mul_of_one_le_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hCard]

/-- Adding time to the same free path can only increase its incidence score. -/
theorem lintegral_coldNativeFreeVisitorWeight_mono_duration (L : SideLength)
    {r t R η : ℝ} (hr : 0 < r) (hrt : r ≤ t) (hη : 0 ≤ η) {m : ℕ} (S : Finset (Child m)) :
    let F := testedMeshVisitorWeight S (torusMeshCenter L) (200 * R) coldNativeSiteOverlap η univ
    (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 L r) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 L t := by
  intro F
  rcases hrt.eq_or_lt with rfl | hrt
  · exact le_rfl
  let u := splitTime r (t - r) hr (sub_pos.mpr hrt)
  let P := configurationPrefix 1 L u
  have hP : MeasurePreserving P (freePathLaw 1 L t) (freePathLaw 1 L r) := by
    have h := measurePreserving_configurationPrefix_freePathLaw 1 L hr (sub_pos.mpr hrt)
    rw [show r + (t - r) = t by ring] at h
    exact h
  let W (ω : ConfigurationPath 1 L) := ENNReal.ofReal (Real.exp (F ω) - 1)
  have hW : Measurable W :=
    ((measurable_testedMeshVisitorWeight S (torusMeshCenter L) (200 * R) coldNativeSiteOverlap η
      MeasurableSet.univ).exp.sub_const 1).ennreal_ofReal
  change (∫⁻ ω, W ω ∂freePathLaw 1 L r) ≤ ∫⁻ ω, W ω ∂freePathLaw 1 L t
  rw [← hP.lintegral_comp hW]
  apply lintegral_mono
  intro ω
  have hSub : canonicalPathVisitedSites S (torusMeshCenter L) (200 * R) (P ω) ⊆
      canonicalPathVisitedSites S (torusMeshCenter L) (200 * R) ω := by
    intro i hi
    obtain ⟨hiS, s, hs⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiS, prefixTime u s, hs⟩
  have hCard : ((canonicalPathVisitedSites S (torusMeshCenter L) (200 * R) (P ω)).card : ℝ) ≤
      (canonicalPathVisitedSites S (torusMeshCenter L) (200 * R) ω).card := by
    exact_mod_cast Finset.card_le_card hSub
  apply ENNReal.ofReal_le_ofReal (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  simp only [F, testedMeshVisitorWeight, indicator_univ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCard hη) (by positivity)

/-- At fixed parent temperature, the actual visitor moment is uniform in the arm
duration and the rounded width within given bounded intervals. -/
theorem exists_coldNativeVisitorScoreMoment_le_fixedTemperature
    (a : {a : ℝ // 0 < a}) (T : Temperature) {density duration maxWidth : ℝ}
    (hDensity : 0 < density) (hDilute : 8 * density * (20 * a.val) ^ 3 ≤ 1)
    (hDuration : 0 < duration) (hWidthMax : 1 ≤ maxWidth) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ density * b.volume → ∀ {r : ℝ}, 0 < r → r ≤ duration → r < T.val⁻¹ / 2 →
      ∀ {m : ℕ}, 0 < m → 1 ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ maxWidth →
      ∀ S : Finset (Child m),
        coldNativeSiteScoreMoment b a T r (torusMeshWidth b.side m) S 1 univ ≤
          ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y)) := by
  obtain ⟨C, hC, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hDensity hDilute
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeTestedMeshVisitorWeight_le hDuration (show (0 : ℝ) ≤ 1 by norm_num)
  let V : ℝ := 4 * Real.pi * (200 * maxWidth + 3) ^ 3
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  let Y := C * K.toReal * V
  refine ⟨Y, by dsimp [Y]; positivity, ?_⟩
  intro b haSide hSide hParticles r hr hrMax hShort m hm hWidth hWidth' S
  let R := torusMeshWidth b.side m
  let F := testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap 1 univ
  have hR : 0 ≤ R := zero_le_one.trans hWidth
  obtain ⟨hHome, hGeom⟩ := coldNativeSiteOverlap_geometry b.side hm hWidth
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap 1 MeasurableSet.univ
  have hFreeMax := hFree b.side hm S (torusMeshCenter b.side) (fun i _ ↦ hHome i)
    coldNativeSiteOverlap (show 0 ≤ 200 * R by positivity) hGeom MeasurableSet.univ
    (A := univ) MeasurableSet.univ (fun _ _ _ ↦ mem_univ _)
  have hBound : (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side duration) ≤
      K * (S.card : ℝ≥0∞) * ENNReal.ofReal V := by
    simp only [measure_univ, ENNReal.one_rpow, mul_one] at hFreeMax
    refine (hFreeMax : _).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hWidth'] : 200 * R + 3 ≤ 200 * maxWidth + 3) 3)
      (by positivity)
  have hTilt : ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side r) ≤
      ENNReal.ofReal ((S.card : ℝ) * Y) := by
    have hMono := lintegral_coldNativeFreeVisitorWeight_mono_duration b.side (R := R) hr hrMax (zero_le_one : (0 : ℝ) ≤ 1) S
    refine (mul_le_mul' le_rfl (hMono.trans hBound)).trans_eq ?_
    dsimp only [Y]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (S.card : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C * K.toReal), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hK]
    ac_rfl
  exact lintegral_canonicalColdArcDensity_expScore_le_of_halfDomination b a T ⟨0, by simp⟩ r hr hShort
    (ENNReal.ofReal C) hF
    (testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap zero_le_one univ)
    (hDom b haSide hSide hParticles) (by positivity) hTilt

/-- At fixed parent temperature and arm duration, every fixed irregularity tilt has
per-site moment cost at most one for sufficiently small regularity scale. -/
theorem eventually_coldNativeIrregularScoreMoment_le_fixedTemperature
    (a : {a : ℝ // 0 < a}) (T : Temperature) {density r maxWidth η : ℝ}
    (hDensity : 0 < density) (hDilute : 8 * density * (20 * a.val) ^ 3 ≤ 1)
    (hr : 0 < r) (hShort : r < T.val⁻¹ / 2) (hWidthMax : 1 ≤ maxWidth) (hη : 0 ≤ η) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ density * b.volume → ∀ {m : ℕ}, 0 < m →
      1 ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ maxWidth → ∀ S : Finset (Child m),
        coldNativeSiteScoreMoment b a T r (torusMeshWidth b.side m) S η
          (goodSiteProjectedIrregular b.side r u) ≤ ENNReal.ofReal (Real.exp (S.card : ℝ)) := by
  obtain ⟨C, hC, hDom⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hDensity hDilute
  obtain ⟨K, hK, hFree⟩ := exists_uniform_freeTestedMeshVisitorWeight_le hr hη
  obtain ⟨c, hc, N, hN, hWiener⟩ := exists_goodSiteProjectedIrregular_wiener_bound
  let V : ℝ := 4 * Real.pi * (200 * maxWidth + 3) ^ 3
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  let W (u : ℝ) : ℝ≥0∞ := (goodSiteIrregularWienerBound r u c N) ^ (1 / 2 : ℝ)
  have hWTop (u : ℝ) : W u ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (goodSiteIrregularWienerBound_ne_top r u c hN)
  let A := C * K.toReal * V
  have hAT : Tendsto (fun u : ℝ ↦ A * (W u).toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_goodSiteIrregularWienerBound_toReal_zero hr hc hN
    simpa only [W, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_zero, mul_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h).const_mul A
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero false)).2 r hr,
    (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero true)).2 r hr,
    (tendsto_order.1 hAT).2 1 zero_lt_one] with u hu hTime₀ hTime₁ hSmall
  intro b haSide hSide hParticles m hm hWidth hWidth' S
  let R := torusMeshWidth b.side m
  let E := goodSiteProjectedIrregular b.side r u
  let F := testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η E
  let B := {w | freeTrajectory 1 b.side r w 0 ∈ E}
  have hE : MeasurableSet E := measurableSet_goodSiteProjectedIrregular _ _ _
  have hB : MeasurableSet B := hE.preimage ((freeTrajectory_continuous 1 b.side r).measurable.comp
    (measurable_id.prodMk measurable_const))
  have hTime (j : Bool) : goodSiteOscillationTime u j ≤ r := by cases j; exact hTime₀.le; exact hTime₁.le
  have hNoise : coordinateWiener 1 B ^ (1 / 2 : ℝ) ≤ W u :=
    ENNReal.rpow_le_rpow (hWiener b.side hr hu hTime) (by norm_num)
  have hR : 0 ≤ R := zero_le_one.trans hWidth
  obtain ⟨hHome, hGeom⟩ := coldNativeSiteOverlap_geometry b.side hm hWidth
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap η hE
  have hFree' := hFree b.side hm S (torusMeshCenter b.side) (fun i _ ↦ hHome i)
    coldNativeSiteOverlap (show 0 ≤ 200 * R by positivity) hGeom hE hB
    (fun w X h ↦ (goodSiteProjectedIrregular_freeTrajectory_iff b.side r u w X).mp h)
  have hVol : 4 * Real.pi * (200 * R + 3) ^ 3 ≤ V := by
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hWidth'] : 200 * R + 3 ≤ 200 * maxWidth + 3) 3)
      (by positivity)
  have hTilt : ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω) - 1) ∂freePathLaw 1 b.side r) ≤
      ENNReal.ofReal (S.card : ℝ) := by
    refine (mul_le_mul' le_rfl (hFree'.trans (mul_le_mul'
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hVol)) hNoise))).trans ?_
    have hENN : ENNReal.ofReal ((S.card : ℝ) * (A * (W u).toReal)) =
        ENNReal.ofReal C * (K * (S.card : ℝ≥0∞) * ENNReal.ofReal V * W u) := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (S.card : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C * K.toReal * V),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C * K.toReal), ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hK, ENNReal.ofReal_toReal (hWTop u)]
      ac_rfl
    rw [← hENN]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hSmall.le)
  exact lintegral_canonicalColdArcDensity_expScore_le_of_halfDomination b a T ⟨0, by simp⟩ r hr hShort
    (ENNReal.ofReal C) hF
    (testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap hη E)
    (hDom b haSide hSide hParticles) (by positivity) hTilt

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {l r : ℝ}
  (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
  (R regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "μ" => canonicalSubperiodLiftedMeasure b (Interaction.hardSphere a) T l hr
local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r R regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r R regularity clearance anchorCap visitorCap

include hl ht

/-- A uniform moment on the mesh gives the visitor field of the actual route-site bounds. -/
theorem coldNative_visitorBound_of_scoreMoment {m n L : ℕ} (hMesh : m = n * L)
    {period ζ Y : ℝ} {p : ℝ≥0∞}
    (hBase : 2 * ENNReal.ofReal (Real.exp (Y - (min anchorCap visitorCap + 1 : ℕ) / (2 * D))) ≤ p)
    (hMoment : ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L period ζ V →
      ∀ (hValid : ∀ w ∈ V, ∀ j, w j < m),
      coldNativeSiteScoreMoment b a T r R (subperiodWitnessSites V hValid) 1 univ ≤
        ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) :
    ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V →
      μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) visitor x w} ≤ p ^ V.card := by
  intro V hV
  have hValid : ∀ w ∈ V, ∀ j, w j < m := fun w hw j ↦ hMesh ▸ hV.2.1 w hw j
  have hTail := measure_subperiodWitness_visitorFailure_le_coldMoment b a T hl hr ht R regularity clearance
    anchorCap visitorCap V hV.1 hValid coldNativeSiteOverlap zero_le_one Y (hMoment V hV hValid)
  exact hTail.trans (pow_le_pow_left' (by simpa only [one_mul] using hBase) _)

/-- A uniform exceptional moment gives the irregularity field of the actual route-site bounds. -/
theorem coldNative_irregularBound_of_scoreMoment {m n L : ℕ} (hMesh : m = n * L)
    {period ζ Y η : ℝ} {p : ℝ≥0∞} (hη : 0 ≤ η)
    (hBase : 2 * ENNReal.ofReal (Real.exp (Y - η / (2 * D))) ≤ p)
    (hu : 0 < regularity) (hTime : ∀ j, goodSiteOscillationTime regularity j ≤ r)
    (hSide : ∀ j, goodSiteOscillationCutoff regularity j < b.side.val / 2)
    (hMoment : ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L period ζ V →
      ∀ (hValid : ∀ w ∈ V, ∀ j, w j < m),
      coldNativeSiteScoreMoment b a T r R (subperiodWitnessSites V hValid) η
        (goodSiteProjectedIrregular b.side r regularity) ≤ ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) :
    ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V →
      μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) irregular x w} ≤ p ^ V.card := by
  intro V hV
  have hValid : ∀ w ∈ V, ∀ j, w j < m := fun w hw j ↦ hMesh ▸ hV.2.1 w hw j
  have hTail := measure_subperiodWitness_irregularFailure_le_coldMoment b a T hl hr ht R regularity clearance
    anchorCap visitorCap V hV.1 hValid coldNativeSiteOverlap hη Y hu hTime hSide (hMoment V hV hValid)
  exact hTail.trans (pow_le_pow_left' hBase _)

end
end BoseEinstein
