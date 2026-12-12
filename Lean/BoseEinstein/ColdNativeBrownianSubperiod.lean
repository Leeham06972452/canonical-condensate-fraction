import BoseEinstein.CanonicalColdIrregularBridgeLimit
import BoseEinstein.CanonicalSubperiodColdBalancedTails

/-! # Brownian regularity on the physical cold subperiod -/

namespace BoseEinstein

open MeasureTheory Set Filter GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Classical Topology

open private tendsto_goodSiteOscillationTime_zero tendsto_goodSiteOscillationCutoff_zero
  from BoseEinstein.CanonicalMarkedIrregularityLimit
open private goodSiteOscillationTime_pos from BoseEinstein.CanonicalMarkedIrregularMesh

noncomputable section

private theorem tendsto_scaled_coldMeshGaussian {t a b k : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hk : 0 < k) (p : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ (-p) * (⌊t / u ^ a⌋₊ : ℝ) * Real.exp (-k * u ^ (-b)))
      (𝓝[>] 0) (𝓝 0) := by
  have hInfinity := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb)
  have hLimit : Tendsto (fun u : ℝ ↦ t * ((u ^ (-b)) ^ ((p + a) / b) * Real.exp (-k * u ^ (-b))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p + a) / b) k hk).comp hInfinity).const_mul t
  have hPos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  refine squeeze_zero' (hPos.mono (fun u hu ↦ by positivity)) ?_ hLimit
  filter_upwards [hPos] with u hu
  have hExp : (-b) * ((p + a) / b) = -(p + a) := by field_simp
  calc
    _ ≤ u ^ (-p) * (t / u ^ a) * Real.exp (-k * u ^ (-b)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Real.rpow_nonneg hu.le _))
        (Real.exp_nonneg _)
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_mul hu.le, hExp,
        show -(p + a) = -p + -a by ring, Real.rpow_add hu]
      ring

/-- The two-scale Wiener exception decays faster than any power of the
regularity parameter, despite the growing number of time bins. -/
theorem tendsto_scaled_goodSiteIrregularWienerBound_toReal_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (p : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ (-p) * (goodSiteIrregularWienerBound t u c M).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have h₀ := tendsto_scaled_coldMeshGaussian (a := 1 / 4) ht
    (by norm_num : 0 < (1 / 8 : ℝ)) (div_pos hc (by norm_num : 0 < (1036800 : ℝ))) p
  have h₁ := tendsto_scaled_coldMeshGaussian (a := 7 / 4) ht
    (by norm_num : 0 < (3 / 20 : ℝ)) (div_pos hc (by norm_num : 0 < (10368 : ℝ))) p
  have hSum := ((h₀.const_mul (3 * M.toReal)).add (h₁.const_mul (3 * M.toReal)))
  simp only [mul_zero, add_zero] at hSum
  apply hSum.congr
  intro u
  have hFinite (j : Bool) (x : ℝ) :
      (⌊t / goodSiteOscillationTime u j⌋₊ : ℝ≥0∞) * (3 * M * ENNReal.ofReal (Real.exp x)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top)
  unfold goodSiteIrregularWienerBound
  rw [ENNReal.toReal_add (hFinite false _) (hFinite true _)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), goodSiteOscillationTime]
  rw [show -c * (u ^ (-(1 / 8) : ℝ) / 1036800) = -(c / 1036800) * u ^ (-(1 / 8) : ℝ) by ring,
    show -c * (u ^ (-(3 / 20) : ℝ) / 10368) = -(c / 10368) * u ^ (-(3 / 20) : ℝ) by ring]
  ring

/-- At any duration in a fixed positive compact interval, a free subperiod
and any of its continuous lifts fail the physical modulus test with
probability at most a prescribed power of the regularity parameter. -/
theorem eventually_uniform_coordinateWiener_goodSiteLiftIrregular_le_rpow
    {tMin tMax : ℝ} (htMin : 0 < tMin) (hRange : tMin ≤ tMax) (p : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ t ∈ Icc tMin tMax, ∀ (L : SideLength), 1 ≤ L.val →
      ∀ (X : Configuration ⟨1, L⟩) (ζ : CoordinatePaths 1 → EuclideanPath),
      (∀ w, IsPathLift (freeTrajectory 1 L t w X) (ζ w)) →
      coordinateWiener 1 {w | goodSiteLiftIrregular t u (ζ w)} ≤ ENNReal.ofReal (u ^ p) := by
  obtain ⟨c, hc, M, hM, hWiener⟩ := exists_goodSiteProjectedIrregular_wiener_bound
  have hSmall := (tendsto_scaled_goodSiteIrregularWienerBound_toReal_zero
    (htMin.trans_le hRange) hc hM p).eventually_lt_const zero_lt_one
  have hτ (j : Bool) := (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero j)).2 tMin htMin
  have hδ (j : Bool) := (tendsto_order.1 (tendsto_goodSiteOscillationCutoff_zero j)).2 (1 / 2) (by norm_num)
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin,
    hSmall, hτ false, hτ true, hδ false, hδ true] with u hu huSmall hTime₀ hTime₁ hCut₀ hCut₁
  intro t ht L hL X ζ hLift
  have ht₀ : 0 < t := htMin.trans_le ht.1
  have hTime (j : Bool) : goodSiteOscillationTime u j ≤ t := by
    cases j
    · exact hTime₀.le.trans ht.1
    · exact hTime₁.le.trans ht.1
  have hCutoff (j : Bool) : goodSiteOscillationCutoff u j < L.val / 2 := by
    cases j
    · linarith only [hL, hCut₀]
    · linarith only [hL, hCut₁]
  let B (t : ℝ) := goodSiteIrregularWienerBound t u c M
  have hBound : B tMax ≤ ENNReal.ofReal (u ^ p) := by
    change goodSiteIrregularWienerBound tMax u c M ≤ _
    rw [← ENNReal.ofReal_toReal (goodSiteIrregularWienerBound_ne_top tMax u c hM)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hu.le, ← div_eq_inv_mul] at huSmall
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hu p)).mp huSmall).le.trans_eq (one_mul _)
  have hMono : B t ≤ B tMax := by
    have hFloor (j : Bool) : (⌊t / goodSiteOscillationTime u j⌋₊ : ℝ≥0∞) ≤
        (⌊tMax / goodSiteOscillationTime u j⌋₊ : ℝ≥0∞) := by
      exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (goodSiteOscillationTime_pos hu j).le)
    exact add_le_add (mul_le_mul' (hFloor false) le_rfl) (mul_le_mul' (hFloor true) le_rfl)
  calc
    _ ≤ coordinateWiener 1 {w | freeTrajectory 1 L t w 0 ∈ goodSiteProjectedIrregular L t u} :=
      measure_mono fun w hw ↦ (goodSiteProjectedIrregular_freeTrajectory_iff L t u w X).mp
        (goodSiteLiftIrregular_mem_projected ht₀ hu hTime hCutoff (hLift w) hw)
    _ ≤ B t := hWiener L ht₀ hu hTime
    _ ≤ _ := hMono.trans hBound

/-- The fourth-root loss in the spatially localized bridge comparison
still decays faster than every power of the regularity parameter. -/
theorem tendsto_scaled_coldBridgeIrregularFactor_toReal_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    {M K : ℝ≥0∞} (hM : M ≠ ∞) (p : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ (-p) * ((2 * (K * (coldBridgeIrregularNoiseBound t u c M false +
      coldBridgeIrregularNoiseBound t u c M true))) ^ (1 / 4 : ℝ)).toReal) (𝓝[>] 0) (𝓝 0) := by
  let W (u : ℝ) := (goodSiteIrregularWienerBound (t / 2) u (c / 32) M).toReal
  have h := tendsto_scaled_goodSiteIrregularWienerBound_toReal_zero
    (div_pos ht (by norm_num : 0 < (2 : ℝ))) (div_pos hc (by norm_num : 0 < (32 : ℝ))) hM (4 * p)
  have hMul : Tendsto (fun u : ℝ ↦ (2 * K.toReal) * (u ^ (-(4 * p)) * W u)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, W] using h.const_mul (2 * K.toReal)
  have hPow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp hMul
  rw [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hPow
  apply hPow.congr'
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin] with u hu
  rw [coldBridgeIrregularNoiseBound_add_eq_wiener t c hu M]
  simp only [Function.comp_def, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [show 2 * K.toReal * (u ^ (-(4 * p)) * W u) =
      u ^ (-(4 * p)) * (2 * (K.toReal * W u)) by ring,
    Real.mul_rpow (Real.rpow_nonneg hu.le _) (by positivity), ← Real.rpow_mul hu.le,
    show -(4 * p) * (1 / 4) = -p by ring]

private theorem eventually_coldBridgeIrregularCharge_mul_le_half {t c : ℝ}
    (ht : 0 < t) (hc : 0 < c) {C M K H : ℝ≥0∞}
    (hC : C ≠ ∞) (hM : M ≠ ∞) (hK : K ≠ ∞) (hH : H ≠ ∞) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      (C * (2 * (K * (coldBridgeIrregularNoiseBound t u c M false +
        coldBridgeIrregularNoiseBound t u c M true))) ^ (1 / 4 : ℝ)) * H ≤ (2 : ℝ≥0∞)⁻¹ := by
  let P (u : ℝ) := 2 * (K * (coldBridgeIrregularNoiseBound t u c M false +
    coldBridgeIrregularNoiseBound t u c M true))
  have hFin (u : ℝ) (hu : 0 < u) : P u ≠ ∞ := by
    dsimp only [P]
    rw [coldBridgeIrregularNoiseBound_add_eq_wiener t c hu M]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hK
      (goodSiteIrregularWienerBound_ne_top _ _ _ hM))
  have hLim : Tendsto (fun u ↦ (C.toReal * (P u ^ (1 / 4 : ℝ)).toReal) * H.toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, P] using
      ((tendsto_coldBridgeIrregularFactor_toReal_zero ht hc hM).const_mul C.toReal).mul_const H.toReal
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with u hu hSmall
  have hTop : C * P u ^ (1 / 4 : ℝ) * H ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (hFin u hu))) hH
  apply (ENNReal.toReal_le_toReal hTop (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using hSmall.le

private theorem coldNativeIrregular_geometric {Q H X Y : ℝ≥0∞} {k : ℕ}
    (hSmall : Q * H ≤ (2 : ℝ≥0∞)⁻¹)
    (hMoment : (k.factorial : ℝ≥0∞)⁻¹ * X ≤ H ^ k * Y) :
    (k.factorial : ℝ≥0∞)⁻¹ * Q ^ k * X ≤ ((2 : ℝ≥0∞)⁻¹) ^ k * Y := by
  calc
    _ = Q ^ k * ((k.factorial : ℝ≥0∞)⁻¹ * X) := by ac_rfl
    _ ≤ Q ^ k * (H ^ k * Y) := mul_le_mul' le_rfl hMoment
    _ = (Q * H) ^ k * Y := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' (pow_le_pow_left' hSmall _) le_rfl

set_option maxHeartbeats 2300000 in
/-- The actual joint cold-site irregularity probability has any prescribed
exponential rate, provided the integrated affine heat moments grow at most
geometrically in the number of marked arms. The regularity threshold is uniform
in the box, parent temperature, and witness list. -/
theorem eventually_measure_subperiodWitness_irregularFailure_le_of_affine
    {t : ℝ} (ht : 0 < t) (q : ℕ) {rate Y : ℝ} (hRate : 0 < rate) (hY : 0 ≤ Y)
    {H : ℝ≥0∞} (hH : H ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box), 1 ≤ b.side.val → 8 * (t + t) ≤ b.side.val ^ 2 →
      ∀ (a : {a : ℝ // 0 < a}) (T : Temperature) {l : ℝ}, 0 < l →
        l + (t + t) = T.val⁻¹ / 2 →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      (∀ k ≤ b.particles, 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - k)) a) T) →
      ∀ {m : ℕ}, 0 < m → ∀ (V : Finset GoodSiteWitness.Position)
        (hValid : ∀ w ∈ V, ∀ j, w j < m) (hV : V.Nonempty)
        (radius clearance : ℝ) (anchorCap visitorCap : ℕ),
      2 * (200 * radius + 3) < (q : ℝ) * torusMeshWidth b.side m →
      let S := subperiodWitnessSites V hValid
      letI : Nonempty S := (Finset.card_pos.mp (show 0 < S.card by
        rw [card_subperiodWitnessSites]
        exact Finset.card_pos.mpr hV)).coe_sort
      (∀ i ∈ S, torusMeshCenter b.side i ∈ torusMeshCell b.side i) →
      let ψ := fun x ↦ Real.exp (-c * coldCoverDistance b.side (200 * radius + 1)
        (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (t + t))
      (∀ k ≤ b.particles, ∀ g : Torus b.side → ColdTorusL2 b.side,
        (∀ x, g x =ᵐ[volume] fun y ↦ (coldLocalizedHeatFeature b.side (16 * (t + t)) ψ y x : ℂ)) →
        (k.factorial : ℝ≥0∞)⁻¹ * (∫⁻ x : Configuration (b.withParticles k),
          ENNReal.ofReal (coldSmearedProductAffineMoment b (b.particles - k) k a T
            (t + t) (fun j ↦ g (x j)))) ≤ H ^ k * ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l (add_pos ht ht)
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteIrregularFailure b (t + t) radius u clearance anchorCap visitorCap) p w} ≤
        ENNReal.ofReal (Real.exp (-rate)) ^ V.card := by
  let d := (2 * q + 1) ^ 3
  let η := 2 * (d : ℝ) * (Y + 2 * Real.log 2 + rate)
  have hη : 0 ≤ η := by
    dsimp only [η]
    positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨c, c₀, C, M, K, hc, hc₀, hC, hM, hK, hKernel⟩ :=
    exists_bridgeEndpointKernel_scaledMeshIrregularWeight_le_localizedHeat ht hη
  refine ⟨c, hc, ?_⟩
  have hτ (i : Bool) := (tendsto_order.1 (tendsto_goodSiteOscillationTime_zero i)).2 (t / 2) (by positivity)
  have hδ (i : Bool) := (tendsto_order.1 (tendsto_goodSiteOscillationCutoff_zero i)).2 (1 / 2) (by norm_num)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hτ false, hτ true, hδ false,
    hδ true, eventually_coldBridgeIrregularCharge_mul_le_half ht hc₀ hC hM hK hH] with u hu ht₀ ht₁ hd₀ hd₁ hSmall
  intro b hb hSide a T l hl hPeriod hZ hZBath m hm V hValid hV radius clearance anchorCap visitorCap hGeom S
  have hS : S.Nonempty := Finset.card_pos.mp (by
    rw [show S.card = V.card from card_subperiodWitnessSites V hValid]
    exact Finset.card_pos.mpr hV)
  let _ : Nonempty S := hS.coe_sort
  intro hHome ψ hAffine
  let r := t + t
  have hr : 0 < r := add_pos ht ht
  have hShort : r < T.val⁻¹ / 2 := by linarith
  let E := goodSiteProjectedIrregular b.side r u
  let F := testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * radius) q η E
  let α : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let center (i : S) := torusMeshCenter b.side i.val
  let R := 200 * radius + 1
  let A := coldCoverRegion b.side R center
  let D := coldCoverDistance b.side R center
  let Q := C * (2 * (K * (coldBridgeIrregularNoiseBound t u c₀ M false +
    coldBridgeIrregularNoiseBound t u c₀ M true))) ^ (1 / 4 : ℝ)
  have hTime (j : Bool) : 2 * goodSiteOscillationTime u j ≤ t := by
    cases j
    · linarith only [ht₀]
    · linarith only [ht₁]
  have hCutoff (j : Bool) : goodSiteOscillationCutoff u j < b.side.val / 2 := by
    cases j
    · linarith only [hb, hd₀]
    · linarith only [hb, hd₁]
  have hCover (i : Child m) (hi : i ∈ S) (x : Torus b.side)
      (hx : torusDistance b.side (torusMeshCenter b.side i) x ≤ 200 * radius) : x ∈ A :=
    ⟨⟨i, hi⟩, hx.trans_lt (lt_add_one _)⟩
  have hψ : Measurable ψ :=
    (((continuous_coldCoverDistance b.side R center).measurable.pow_const 2).const_mul (-c)).div_const r |>.exp
  have hψ₁ (x : Torus b.side) : ψ x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) hr.le)
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side)
    (200 * radius) q η (measurableSet_goodSiteProjectedIrregular b.side r u)
  have hF₀ := testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * radius) q hη E
  have hGeo (k : ℕ) (hk : k ≤ b.particles) :
      canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F ≤
        ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y)) := by
    have hN : b.particles - k + k = b.particles := Nat.sub_add_cancel hk
    have hFull : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - k + k)) a) T := by
      rw [hN]
      exact hZ
    have hMajor (p : LabelledEndpoints (b.withParticles 1)) :
        bridgeEndpointKernel (b.withParticles 1) r (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
          Q * coldSingletonLocalizedHeatTest b (16 * r) ψ p := by
      simpa only [one_mul, ENNReal.ofReal_one] using
        hKernel b hSide hm S (torusMeshCenter b.side) hHome q hGeom hu hTime
          (isOpen_coldCoverRegion b.side R center) hCover D
          (coldCoverDistance_nonneg b.side R center) (coldCoverDistance_le_torusDistance b.side R center)
          (z := 1) zero_le_one le_rfl p
    obtain ⟨g, hg, hBound⟩ := exists_canonicalColdUnorderedScoreCoefficient_le_affineHeatMoment b
      (b.particles - k) k a T α r hr hShort hF Q (show 0 < 16 * r by positivity) hψ hψ₁ hMajor
      (hZBath k hk) hFull
    have hLhs : canonicalColdUnorderedScoreCoefficient (b.withParticles (b.particles - k + k)) a T α
        r hr hShort k F = canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F := by
      rw [hN]
    rw [hLhs] at hBound
    exact hBound.trans (coldNativeIrregular_geometric hSmall (hAffine k hk g hg))
  have hMoment := lintegral_canonicalColdArcDensity_expScore_le_of_geometricCoefficients b a T α r hr hShort
    hF hF₀ ((V.card : ℝ) * Y) hGeo
  have hCard : 1 ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hV
  have hLaplace : _ ≤ ENNReal.ofReal (Real.exp ((V.card : ℝ) * (Y + Real.log 2))) :=
    hMoment.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hCard) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))])))
  refine (measure_subperiodWitness_irregularFailure_le_coldMoment b a T hl hr hPeriod radius u clearance
    anchorCap visitorCap V hV hValid q hη (Y + Real.log 2) hu
    (fun j ↦ by linarith only [hTime j, ht]) hCutoff hLaplace).trans ?_
  apply pow_le_pow_left'
  rw [show η / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)) = Y + 2 * Real.log 2 + rate by
    dsimp only [η, d]
    have hD : (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hD]]
  calc
    _ = ENNReal.ofReal (Real.exp (Real.log 2 + ((Y + Real.log 2) - (Y + 2 * Real.log 2 + rate)))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      linarith

end
end BoseEinstein
