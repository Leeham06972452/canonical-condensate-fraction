import BoseEinstein.ExchangeFillingNativeCrossGradient

/-! The actual full screening-angle gradient is dominated by the mixed-pair collision count. -/

namespace BoseEinstein

open Set MeasureTheory
open scoped BigOperators Classical
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- Differentiate a mixed test while moving one chosen physical or
auxiliary coordinate of the joint input configuration. -/
def exchangeFillingNativeCrossPairPath (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M))
    (i : Fin X.1) (a : Fin Y.1) (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (t : ℝ) : ℝ :=
  exchangeFillingCrossTorusPairTest L M o p r ζ
    (X.2 i + exchangeTorusShift L k.1 ((if k.2 = .inl i then 1 else 0) * t))
    (Y.2 a + exchangeTorusShift M k.1 ((if k.2 = .inr a then 1 else 0) * t))

/-- Actual screening gradient squared, for the physical-only screen
against all physical particles in the input configuration. -/
def exchangeFillingNativeCrossScreenGradient (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) : ℝ :=
  ∑ a : Fin Y.1, ∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1),
    deriv (fun t ↦ exchangeScreenAngle Finset.univ
      (fun i ↦ exchangeFillingNativeCrossPairPath o p r ζ X Y i a k t)) 0 ^ 2

private theorem exchangeFillingNativeCrossPairPath_sum (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M))
    (i : Fin X.1) (a : Fin Y.1) :
    (∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), deriv (exchangeFillingNativeCrossPairPath o p r ζ X Y i a k) 0 ^ 2) =
      ∑ j : Fin 3,
        ((deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
          (X.2 i + exchangeTorusShift L j t) (Y.2 a)) 0) ^ 2 +
        (deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
          (X.2 i) (Y.2 a + exchangeTorusShift M j t)) 0) ^ 2) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type]
  have hL (l : Fin X.1) :
      deriv (exchangeFillingNativeCrossPairPath o p r ζ X Y i a (j, Sum.inl l)) 0 ^ 2 =
        if l = i then (deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
          (X.2 i + exchangeTorusShift L j t) (Y.2 a)) 0) ^ 2 else 0 := by
    change deriv (fun t ↦ exchangeFillingNativeCrossPairPath o p r ζ X Y i a (j, Sum.inl l) t) 0 ^ 2 = _
    by_cases hl : l = i
    · subst l
      simp only [exchangeFillingNativeCrossPairPath, ite_true, one_mul, Sum.inl_ne_inr,
        ite_false, zero_mul, exchangeTorusShift_zero, add_zero]
    · simp [exchangeFillingNativeCrossPairPath, hl]
  have hM (l : Fin Y.1) :
      deriv (exchangeFillingNativeCrossPairPath o p r ζ X Y i a (j, Sum.inr l)) 0 ^ 2 =
        if l = a then (deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
          (X.2 i) (Y.2 a + exchangeTorusShift M j t)) 0) ^ 2 else 0 := by
    change deriv (fun t ↦ exchangeFillingNativeCrossPairPath o p r ζ X Y i a (j, Sum.inr l) t) 0 ^ 2 = _
    by_cases hl : l = a
    · subst l
      simp only [exchangeFillingNativeCrossPairPath, Sum.inr_ne_inl, ite_false, zero_mul,
        exchangeTorusShift_zero, add_zero, ite_true, one_mul]
    · simp [exchangeFillingNativeCrossPairPath, hl]
  simp_rw [hL, hM, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

set_option maxHeartbeats 1100000 in
/-- The actual squared full gradient over the physical and auxiliary
coordinates is bounded by the native close-pair count. -/
theorem exists_exchangeFillingNativeCrossScreenGradient_le :
    ∃ C > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      {H δ r B : ℝ}, H ≤ L.val → H ≤ M.val → 0 < r → 6 * r < L.val → 6 * r < M.val →
      3 * r < δ → 0 ≤ B →
      ∀ {ζ : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ smoothOrder ζ →
      Function.support ζ ⊆ localExchangeInset H δ →
      (∀ z, ζ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖fderiv ℝ ζ z‖ ≤ B / r) →
      ∀ (W : Set (Torus L)), IsClosed W →
      (∀ x ∈ W, ∀ k, localExchangeLift L o x k ∈ Ioo 0 H) →
      (∀ x y, x ∉ W → exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0) →
      ∀ (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)),
        exchangeFillingNativeCrossScreenGradient o p r ζ X Y ≤
          Real.pi ^ 2 * (6 * ((B + C) / r) ^ 2) *
            (localExchangeCrossCollision
              (localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)) (X, Y)).toReal := by
  obtain ⟨C, hC, hPair⟩ := exists_exchangeFillingNativeCrossGradient_bound
  refine ⟨C, hC, fun L M o p {H δ r B} hL hM hr hRadL hRadM hMargin hB
    {ζ} hζ hSupp hRange hGrad W hClosed hInt hInactive X Y ↦ ?_⟩
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  let q (a : Fin Y.1) (i : Fin X.1) (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) :=
    exchangeFillingNativeCrossPairPath o p r ζ X Y i a k
  let dq a i k := deriv (q a i k) 0
  have hδ : 0 < δ := by linarith
  have hD a i k : HasDerivAt (q a i k) (dq a i k) 0 :=
    (differentiableAt_exchangeFillingCrossTorusPair_shift L M o p hδ hM hr hRadL hζ hSupp (X.2 i) (Y.2 a)
      k.1 (if k.2 = .inl i then 1 else 0) (if k.2 = .inr a then 1 else 0)).hasDerivAt
  have hQ a i k : q a i k 0 ∈ Icc (0 : ℝ) 1 := by
    change exchangeFillingCrossTorusPairTest L M o p r ζ _ _ ∈ _
    simp only [mul_zero, exchangeTorusShift_zero, add_zero]
    have hZ := hRange (localExchangeLift M p (Y.2 a))
    have hP := exchangeTorusPairTest_mem_Icc L r (fun _ ↦ 1) (X.2 i)
      (localExchangeTransport M L p o (Y.2 a)) (by norm_num)
    change _ * _ ∈ _
    exact ⟨mul_nonneg hZ.1 hP.1, (mul_le_of_le_one_right hZ.1 hP.2).trans hZ.2⟩
  have hLocal a i : (∑ k, dq a i k ^ 2) ≤ if (X.2 i, Y.2 a) ∈ R then 6 * ((B + C) / r) ^ 2 else 0 := by
    dsimp only [dq, q]
    rw [exchangeFillingNativeCrossPairPath_sum]
    simpa only [R, localExchangeCollisionRegion, mem_ofPred_eq,
      torusDistance_comm M (localExchangeTransport L M o p (X.2 i)) (Y.2 a)] using
      hPair L M o p hL hM hr hRadM hMargin hB (hζ.of_le (by simp)) hSupp hRange hGrad
        W hClosed hInt hInactive (X.2 i) (Y.2 a)
  have h := sum_exchangeScreenAngle_deriv_sq_le_crossCollision R (X, Y) univ (fun _ _ _ ↦ mem_univ _)
    q dq (fun _ ↦ 0) (6 * ((B + C) / r) ^ 2)
    (fun a i k _ ↦ (hQ a i k).1) (fun a i k _ ↦ (hQ a i k).2) (fun a i k _ ↦ hD a i k)
    (fun a i _ ↦ hLocal a i)
  simpa only [mem_univ, Finset.filter_true, exchangeFillingNativeCrossScreenGradient, q, R] using h

/-- Read independently labelled physical and auxiliary configurations
in the native pre-screening two-torus position space. -/
def exchangeFillingNativeLabelInput
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) :
    Fin X.1 ⊕ Fin Y.1 → Torus L ⊕ Torus M :=
  Sum.elim (Sum.inl ∘ X.2) (Sum.inr ∘ Y.2)

set_option maxHeartbeats 950000 in
/-- For the physical-only screen, the kinetic cost appearing in the
native exchange is exactly the full independent-configuration gradient. -/
theorem exchangeFillingNativeInputScreenGradient_eq
    (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) :
    let x := exchangeFillingNativeLabelInput X Y
    let θ := exchangeFillingNativeScreenAngle (ι := Fin X.1 ⊕ Fin Y.1) o p ζ r false
    (∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), ∑ a : Fin X.1 ⊕ Fin Y.1,
      exchangeFillingInputDirectionalDerivative k.2 k.1 (θ a) x ^ 2) =
      exchangeFillingNativeCrossScreenGradient o p r ζ X Y := by
  let x := exchangeFillingNativeLabelInput X Y
  let θ := exchangeFillingNativeScreenAngle (ι := Fin X.1 ⊕ Fin Y.1) o p ζ r false
  have hL (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (i : Fin X.1) (t : ℝ) :
      exchangeFillingInputShiftAt k.2 k.1 t x (.inl i) =
        Sum.inl (X.2 i + exchangeTorusShift L k.1 ((if k.2 = .inl i then 1 else 0) * t)) := by
    by_cases hi : k.2 = .inl i
    · rw [exchangeFillingInputShiftAt, hi, Function.update_self, ite_eq_left rfl]
      simp only [one_mul]
      rfl
    · rw [exchangeFillingInputShiftAt, Function.update_of_ne (Ne.symm hi), ite_eq_right hi]
      simp [x, exchangeFillingNativeLabelInput, Function.comp_apply]
  have hM (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (a : Fin Y.1) (t : ℝ) :
      exchangeFillingInputShiftAt k.2 k.1 t x (.inr a) =
        Sum.inr (Y.2 a + exchangeTorusShift M k.1 ((if k.2 = .inr a then 1 else 0) * t)) := by
    by_cases hi : k.2 = .inr a
    · rw [exchangeFillingInputShiftAt, hi, Function.update_self, ite_eq_left rfl]
      simp only [one_mul]
      rfl
    · rw [exchangeFillingInputShiftAt, Function.update_of_ne (Ne.symm hi), ite_eq_right hi]
      simp [x, exchangeFillingNativeLabelInput, Function.comp_apply]
  have hPhys (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (i : Fin X.1) :
      exchangeFillingInputDirectionalDerivative k.2 k.1 (θ (.inl i)) x = 0 := by
    unfold exchangeFillingInputDirectionalDerivative
    have hEq : (fun t ↦ θ (.inl i) (exchangeFillingInputShiftAt k.2 k.1 t x)) = fun _ ↦ 0 := by
      funext t
      exact exchangeFillingNativeScreenAngle_eq_zero_of_physical o p ζ r false _ _ (hL k i t)
    rw [hEq, deriv_const]
  have hAux (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (a : Fin Y.1) :
      exchangeFillingInputDirectionalDerivative k.2 k.1 (θ (.inr a)) x =
        deriv (fun t ↦ exchangeScreenAngle Finset.univ
          (fun i ↦ exchangeFillingNativeCrossPairPath o p r ζ X Y i a k t)) 0 := by
    unfold exchangeFillingInputDirectionalDerivative
    congr 1
    funext t
    unfold θ exchangeFillingNativeScreenAngle
    rw [hM]
    dsimp only
    unfold exchangeScreenAngle
    rw [Fintype.prod_sum_type]
    have hSame (b : Fin Y.1) :
        (if Sum.inr b = (Sum.inr a : Fin X.1 ⊕ Fin Y.1) then 0 else
          exchangeFillingNativePairScreen o p ζ r false
            (Y.2 a + exchangeTorusShift M k.1 ((if k.2 = .inr a then 1 else 0) * t))
            (exchangeFillingInputShiftAt k.2 k.1 t x (.inr b))) = 0 := by
      by_cases hb : b = a <;> simp [hb, hM, exchangeFillingNativePairScreen]
    have hCross (i : Fin X.1) :
        (if Sum.inl i = (Sum.inr a : Fin X.1 ⊕ Fin Y.1) then 0 else
          exchangeFillingNativePairScreen o p ζ r false
            (Y.2 a + exchangeTorusShift M k.1 ((if k.2 = .inr a then 1 else 0) * t))
            (exchangeFillingInputShiftAt k.2 k.1 t x (.inl i))) =
        exchangeFillingNativeCrossPairPath o p r ζ X Y i a k t := by
      simp [hL, exchangeFillingNativePairScreen, exchangeFillingNativeCrossPairPath]
    simp_rw [hSame, hCross]
    simp
  change (∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), ∑ a : Fin X.1 ⊕ Fin Y.1,
    exchangeFillingInputDirectionalDerivative k.2 k.1 (θ a) x ^ 2) = _
  calc
    _ = ∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), ∑ a : Fin Y.1,
        deriv (fun t ↦ exchangeScreenAngle Finset.univ
          (fun i ↦ exchangeFillingNativeCrossPairPath o p r ζ X Y i a k t)) 0 ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_sum_type]
      simp_rw [hPhys, hAux, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add]
    _ = _ := Finset.sum_comm

theorem isClosed_exchangeFillingNativeLowerScreenRegion {H K : ℝ}
    (hL : H ≤ L.val) (hK : 0 < K) :
    IsClosed (exchangeFillingNativeLowerScreenRegion o H K) := by
  let C := canonicalExchangeCollar H (K / 8) (6 * K)
  have hδ : 0 < K / 8 := by positivity
  have hInside : C ⊆ localHalfOpenCube 0 L.val :=
    fun _ hz ↦ localExchange_cube_subset hL (localExchangeInset_subset hδ hz.1)
  have hKc : IsCompact C := (isCompact_univ_pi (fun _ ↦ isCompact_Icc)
    : IsCompact (localExchangeInset H (K / 8))).of_isClosed_subset
      (isClosed_canonicalExchangeCollar H (K / 8) (6 * K)) (fun _ h ↦ h.1)
  have hEq : exchangeFillingNativeLowerScreenRegion o H K = localExchangeProject L o '' C := by
    ext x
    constructor
    · intro h
      exact ⟨_, h, localExchangeProject_lift L o x⟩
    · rintro ⟨z, hz, rfl⟩
      change localExchangeLift L o (localExchangeProject L o z) ∈ C
      rw [localExchangeLift_project L o z (hInside hz)]
      exact hz
  rw [hEq]
  exact (hKc.image (continuous_localExchangeProject L o)).isClosed

open private lintegral_localExchangeCrossCollision_torus_le localExchangeCrossCollision_ne_top
  from BoseEinstein.ExchangeFillingScreeningCountsWave

open scoped ENNReal in
private theorem lintegral_exchangeFillingNativeCrossGradient_le_of_collision
    {v : Interaction} (s : FockSpectralTrial M v) (hStat : s.translationInvariantSpatialMeans)
    (P : Measure (CoherentPositionConfiguration (Torus L))) [SFinite P]
    {r D C : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hC : 0 ≤ C) (hDensity : s.meanParticles / M.val ^ 3 ≤ C)
    (W : Set (Torus L)) (hW : MeasurableSet W) (ζ : (Fin 3 → ℝ) → ℝ)
    (hPoint : ∀ X Y, exchangeFillingNativeCrossScreenGradient o p r ζ X Y ≤
      (D / r ^ 2) * (localExchangeCrossCollision
        (localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)) (X, Y)).toReal) :
    (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient o p r ζ z.1 z.2)
      ∂P.prod s.exchangePositionMeasure) ≤
      ENNReal.ofReal (108 * Real.pi * D * C * r) * ∫⁻ X, localExchangePositionCount W X ∂P := by
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  have hTransport := measurable_localExchangeTransport L M o p
  have hPoint' X Y :
      ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient o p r ζ X Y) ≤
        ENNReal.ofReal (D / r ^ 2) * localExchangeCrossCollision R (X, Y) := by
    refine (ENNReal.ofReal_le_ofReal (hPoint X Y)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (localExchangeCrossCollision_ne_top R (X, Y))]
  have hFirst (Q : Set (Torus M)) (hQ : MeasurableSet Q) :
      (∫⁻ x, localExchangePositionCount Q x ∂s.exchangePositionMeasure) ≤ ENNReal.ofReal C * volume Q := by
    rw [s.lintegral_exchangePositionCount_eq hStat hQ]
    gcongr
  have hIntCount := lintegral_localExchangeCrossCollision_torus_le M P s.exchangePositionMeasure hW hTransport hr hFirst
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (D / r ^ 2) * localExchangeCrossCollision R z ∂P.prod s.exchangePositionMeasure :=
      lintegral_mono fun z ↦ hPoint' z.1 z.2
    _ = ENNReal.ofReal (D / r ^ 2) * ∫⁻ z, localExchangeCrossCollision R z ∂P.prod s.exchangePositionMeasure :=
      lintegral_const_mul _ (measurable_localExchangeCrossCollision
        (measurableSet_localExchangeCollisionRegion M hW hTransport (3 * r)))
    _ ≤ ENNReal.ofReal (D / r ^ 2) * ((ENNReal.ofReal C * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) *
        ∫⁻ X, localExchangePositionCount W X ∂P) := by gcongr
    _ = _ := by
      have hFactor : (D / r ^ 2) * (C * (4 * Real.pi * (3 * r) ^ 3)) = 108 * Real.pi * D * C * r := by
        field_simp
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity), hFactor]

open scoped ENNReal in
set_option maxHeartbeats 1500000 in
/-- Against the actual stationary auxiliary trial, the lower
physical-only screening gradient costs at most (C r) times the
auxiliary density cap and the physical collar count. -/
theorem exists_lintegral_exchangeFillingNativeLowerScreenGradient_le :
    ∃ C₀ > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      {v : Interaction} (s : FockSpectralTrial M v), s.translationInvariantSpatialMeans →
      ∀ (P : Measure (CoherentPositionConfiguration (Torus L))), ∀ [SFinite P],
      ∀ {H K r C : ℝ}, H ≤ L.val → H ≤ M.val → 0 < K → 0 < r →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 → 0 ≤ C → s.meanParticles / M.val ^ 3 ≤ C →
      (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient o p r
        (canonicalExchangeLowerScreen H K) z.1 z.2) ∂P.prod s.exchangePositionMeasure) ≤
        ENNReal.ofReal (C₀ * C * r) *
          ∫⁻ X, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion o H K) X ∂P := by
  obtain ⟨A, hA, hAgrad⟩ := exists_canonicalExchangeLowerScreen_fderiv_bound
  obtain ⟨B, hB, hBgrad⟩ := exists_exchangeFillingNativeCrossScreenGradient_le
  let E := Real.pi ^ 2 * (6 * (A + B) ^ 2)
  let C₀ := 108 * Real.pi * E
  refine ⟨C₀, by positivity, fun L M o p {v} s hStat P _ {H K r C}
    hL hM hK hr hRadL hRadM hSmall hC hDensity ↦ ?_⟩
  let W := exchangeFillingNativeLowerScreenRegion o H K
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  have hMeasW : MeasurableSet W := measurableSet_exchangeFillingNativeLowerScreenRegion o H K
  have hClosed := isClosed_exchangeFillingNativeLowerScreenRegion o hL hK
  have hInt (x : Torus L) (hx : x ∈ W) (k : Fin 3) : localExchangeLift L o x k ∈ Ioo 0 H := by
    have hZ : localExchangeLift L o x ∈ canonicalExchangeCollar H (K / 8) (6 * K) := hx
    obtain ⟨hA, hB⟩ := hZ.1 k (mem_univ k)
    exact ⟨by linarith, by linarith⟩
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeLowerScreen H K) x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeLowerCollar L M o p hL hM hK hr hSmall h).1
  have hG (z : Fin 3 → ℝ) : ‖fderiv ℝ (canonicalExchangeLowerScreen H K) z‖ ≤ A / r :=
    (hAgrad H hK z).trans (div_le_div_of_nonneg_left hA.le hr (by linarith))
  have hScale : Real.pi ^ 2 * (6 * ((A + B) / r) ^ 2) = E / r ^ 2 := by
    unfold E
    ring
  have hPoint (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) :
      exchangeFillingNativeCrossScreenGradient o p r (canonicalExchangeLowerScreen H K) X Y ≤
        (E / r ^ 2) * (localExchangeCrossCollision R (X, Y)).toReal := by
    have h := hBgrad L M o p hL hM hr hRadL hRadM (by linarith : 3 * r < K / 4) hA.le
      (contDiff_canonicalExchangeLowerScreen H K) (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1)
      (canonicalExchangeLowerScreen_mem_Icc H K) hG W hClosed hInt hInactive X Y
    rwa [hScale] at h
  exact lintegral_exchangeFillingNativeCrossGradient_le_of_collision o p s hStat P hr
    (by positivity : 0 ≤ E) hC hDensity W hMeasW _ hPoint

/-- The enlarged physical region charged by the upper screen. -/
def exchangeFillingNativeUpperScreenRegion (K : ℝ) : Set (Torus L) :=
  localExchangeLift L o ⁻¹' localExchangeInset (5 * K) (K / 16)

private theorem isClosed_exchangeFillingNativeUpperScreenRegion {K : ℝ}
    (hL : 5 * K ≤ L.val) (hK : 0 < K) :
    IsClosed (exchangeFillingNativeUpperScreenRegion o K) := by
  let C := localExchangeInset (5 * K) (K / 16)
  have hKc : IsCompact C := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hEq : exchangeFillingNativeUpperScreenRegion o K = localExchangeProject L o '' C := by
    ext x
    constructor
    · intro h
      exact ⟨_, h, localExchangeProject_lift L o x⟩
    · rintro ⟨z, hz, rfl⟩
      change localExchangeLift L o (localExchangeProject L o z) ∈ C
      rwa [localExchangeLift_project L o z (localExchange_cube_subset hL
        (localExchangeInset_subset (by positivity : 0 < K / 16) hz))]
  rw [hEq]
  exact (hKc.image (continuous_localExchangeProject L o)).isClosed

private theorem exchangeFillingNativeCrossTorus_activeUpperRegion
    {K r : ℝ} (hL : 5 * K ≤ L.val)
    (hK : 0 < K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 16)
    {x : Torus L} {y : Torus M}
    (h : exchangeFillingCrossTorusPairTest L M o p r
      (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) x y ≠ 0) :
    x ∈ exchangeFillingNativeUpperScreenRegion o K := by
  let ζ := canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
  have hSupp := support_canonicalExchangeInsetCutoff_subset (H := 5 * K) (by linarith : K / 8 < K / 4)
  obtain ⟨hZone, hClose⟩ := exchangeFillingCrossTorusPairTest_active L M o p hr ζ h
  have hy := hSupp hZone
  have hyChart : y ∈ localExchangeCell M p (5 * K) := localExchangeInset_subset (by positivity) hy
  have hyLift := localExchangeLift_transport M L p o hL hyChart
  have hyInset : localExchangeLift L o (localExchangeTransport M L p o y) ∈ localExchangeInset (5 * K) (K / 8) :=
    hyLift.symm ▸ hy
  have hMargin : 3 * r < K / 8 := by linarith
  have hx := localExchangeCell_mem_of_torusDistance_le L o hL hMargin hyInset hClose.le
  have hNear := (localExchangeProject_torusDistance_le_iff L o hL hMargin hyInset hx).mp
    (by simpa only [localExchangeProject_lift] using hClose.le)
  intro j _
  have hDiff : |localExchangeLift M p y j - localExchangeLift L o x j| ≤ 3 * r := by
    have hD := (coordinate_abs_le_positionDisplacementNorm
      (localExchangeLift L o (localExchangeTransport M L p o y) - localExchangeLift L o x) j).trans hNear
    exact hyLift ▸ hD
  have hb := hy j (mem_univ j)
  have hd := abs_le.mp hDiff
  exact ⟨by linarith [hb.1, hd.2], by linarith [hb.2, hd.1]⟩

open scoped ENNReal in
set_option maxHeartbeats 1450000 in
/-- The original upper physical-output screen has the same (O(r))
kinetic coefficient against the actual stationary auxiliary trial. -/
theorem exists_lintegral_exchangeFillingNativeUpperScreenGradient_le :
    ∃ C₀ > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      {v : Interaction} (s : FockSpectralTrial M v), s.translationInvariantSpatialMeans →
      ∀ (P : Measure (CoherentPositionConfiguration (Torus L))), ∀ [SFinite P],
      ∀ {K r C : ℝ}, 5 * K ≤ L.val → 5 * K ≤ M.val → 0 < K → 0 < r →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 16 → 0 ≤ C → s.meanParticles / M.val ^ 3 ≤ C →
      (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient o p r
        (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) z.1 z.2)
        ∂P.prod s.exchangePositionMeasure) ≤ ENNReal.ofReal (C₀ * C * r) *
          ∫⁻ X, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion o K) X ∂P := by
  obtain ⟨A, hA, hAgrad⟩ := exists_canonicalExchangeInsetCutoff_fderiv_bound
  obtain ⟨B, hB, hBgrad⟩ := exists_exchangeFillingNativeCrossScreenGradient_le
  let E := Real.pi ^ 2 * (6 * (A + B) ^ 2)
  let C₀ := 108 * Real.pi * E
  refine ⟨C₀, by positivity, fun L M o p {v} s hStat P _ {K r C}
    hL hM hK hr hRadL hRadM hSmall hC hDensity ↦ ?_⟩
  let W := exchangeFillingNativeUpperScreenRegion o K
  let ζ := canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
  have hClosed := isClosed_exchangeFillingNativeUpperScreenRegion o hL hK
  have hInt (x : Torus L) (hx : x ∈ W) (k : Fin 3) : localExchangeLift L o x k ∈ Ioo 0 (5 * K) := by
    have hZ : localExchangeLift L o x ∈ localExchangeInset (5 * K) (K / 16) := hx
    obtain ⟨hA, hB⟩ := hZ k (mem_univ k)
    exact ⟨by linarith, by linarith⟩
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeUpperRegion o p hL hK hr hSmall h)
  have hab : K / 8 < K / 4 := by linarith
  have hG (z : Fin 3 → ℝ) : ‖fderiv ℝ ζ z‖ ≤ A / r :=
    (hAgrad (5 * K) (K / 8) (K / 4) hab z).trans (div_le_div_of_nonneg_left hA.le hr (by linarith))
  apply lintegral_exchangeFillingNativeCrossGradient_le_of_collision o p s hStat P hr
    (by positivity : 0 ≤ E) hC hDensity W hClosed.measurableSet ζ
  intro X Y
  have h := hBgrad L M o p hL hM hr hRadL hRadM (by linarith : 3 * r < K / 8) hA.le
    (contDiff_canonicalExchangeInsetCutoff _ _ _) (support_canonicalExchangeInsetCutoff_subset hab)
    (canonicalExchangeInsetCutoff_mem_Icc _ _ _) hG W hClosed hInt hInactive X Y
  have hScale : Real.pi ^ 2 * (6 * ((A + B) / r) ^ 2) = E / r ^ 2 := by
    unfold E
    ring
  rwa [hScale] at h

end
end BoseEinstein
