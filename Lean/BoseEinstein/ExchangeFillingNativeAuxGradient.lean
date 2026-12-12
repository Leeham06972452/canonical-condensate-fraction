import BoseEinstein.ExchangeFillingNativeScreenGradient
import BoseEinstein.CanonicalExchangeIdealIntensity

/-! Same-auxiliary proximity derivatives in the ideal-input screen. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology BigOperators Classical ENNReal
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A one-torus screen derivative computed in the Cartesian directions
of both original input labels. -/
theorem hasDerivAt_exchangeFillingAuxPair_shift (M : SideLength) (p : Torus M)
    {H δ r : ℝ} (hM : H ≤ M.val) (hδ : 0 < δ) (hr : 0 < r) (hRad : 6 * r < M.val)
    {ζ : (Fin 3 → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    {D : ℝ} (hD : 0 ≤ D) (hGrad : ∀ z, ‖fderiv ℝ ζ z‖ ≤ D)
    (x y : Torus M) (j : Fin 3) (dx dy : ℝ) :
    ∃ d, HasDerivAt (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
      (x + exchangeTorusShift M j (dx * t)) (y + exchangeTorusShift M j (dy * t))) d 0 := by
  obtain ⟨dw, hDw, _⟩ := exists_hasDerivAt_exchangeFillingZone M p hM hδ hD hζ hSupp hGrad y j
  have hDw' : HasDerivAt (fun t ↦ localExchangeAngle M p ζ (y + exchangeTorusShift M j t)) dw (dy * 0) :=
    by simpa only [mul_zero] using hDw
  have h := hDw'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul dy)
  have h' : HasDerivAt (fun t ↦ localExchangeAngle M p ζ (y + exchangeTorusShift M j (dy * t))) (dw * dy) 0 := by
    change HasDerivAt (fun t : ℝ ↦ localExchangeAngle M p ζ (y + exchangeTorusShift M j (dy * t)))
      (dw * (dy * 1)) 0 at h
    rwa [mul_one] at h
  exact ⟨_, hasDerivAt_exchangeTorusPairTest M hr hRad _ x y j dx dy (dw * dy) h'⟩

set_option maxHeartbeats 1100000 in
/-- The same-auxiliary test has a six-component derivative bound
supported on the auxiliary collar and the proximity ball. -/
theorem exists_exchangeFillingNativeAuxPairGradient_le :
    ∃ C > (0 : ℝ), ∀ (M : SideLength) (p : Torus M) {H δ r B : ℝ},
      H ≤ M.val → 0 < δ → 0 < r → 6 * r < M.val → 0 ≤ B →
      ∀ {ζ : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ 1 ζ → Function.support ζ ⊆ localExchangeInset H δ →
      (∀ z, ζ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖fderiv ℝ ζ z‖ ≤ B / r) →
      ∀ (V : Set (Torus M)), IsClosed V → (∀ y, y ∉ V → localExchangeAngle M p ζ y = 0) →
      ∀ x y : Torus M,
      (∑ j : Fin 3,
        ((deriv (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
          (x + exchangeTorusShift M j t) y) 0) ^ 2 +
        (deriv (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
          x (y + exchangeTorusShift M j t)) 0) ^ 2)) ≤
        if y ∈ V ∧ torusDistance M y x ≤ 3 * r then 6 * ((B + C) / r) ^ 2 else 0 := by
  obtain ⟨C, hC, hPair⟩ := exists_exchangeTorusPairTest_gradient_bound
  refine ⟨C, hC, fun M p {H δ r B} hM hδ hr hRad hB {ζ} hζ hSupp hRange hGrad V hClosed hZone x y ↦ ?_⟩
  let Z := localExchangeAngle M p ζ
  change (∑ j : Fin 3,
    ((deriv (fun t ↦ exchangeTorusPairTest M r Z (x + exchangeTorusShift M j t) y) 0) ^ 2 +
      (deriv (fun t ↦ exchangeTorusPairTest M r Z x (y + exchangeTorusShift M j t)) 0) ^ 2)) ≤ _
  by_cases hy : y ∈ V
  · have hDer (j : Fin 3) := exists_hasDerivAt_exchangeFillingZone M p hM hδ (div_nonneg hB hr.le)
      hζ hSupp hGrad y j
    choose dw hDw using hDer
    have hxDer (j : Fin 3) :
        deriv (fun t ↦ exchangeTorusPairTest M r Z (x + exchangeTorusShift M j t) y) 0 =
          Z y * torusVacancyPartial M r 0 j (y - x) := by
      have h0 : HasDerivAt (fun t ↦ Z (y + exchangeTorusShift M j (0 * t))) 0 0 := by
        simpa only [zero_mul, exchangeTorusShift_zero, add_zero] using hasDerivAt_const (0 : ℝ) (Z y)
      have hD := hasDerivAt_exchangeTorusPairTest M hr hRad Z x y j 1 0 0 h0
      simpa only [zero_mul, one_mul, exchangeTorusShift_zero, add_zero, zero_sub, mul_neg, mul_one,
        sub_neg_eq_add, zero_add] using hD.deriv
    have hyDer (j : Fin 3) :
        deriv (fun t ↦ exchangeTorusPairTest M r Z x (y + exchangeTorusShift M j t)) 0 =
          dw j * (1 - torusVacancyCutoff M r 0 (y - x)) - Z y * torusVacancyPartial M r 0 j (y - x) := by
      have h0 : HasDerivAt (fun t ↦ Z (y + exchangeTorusShift M j (1 * t))) (dw j) 0 := by
        simpa only [one_mul] using (hDw j).1
      have hD := hasDerivAt_exchangeTorusPairTest M hr hRad Z x y j 0 1 (dw j) h0
      simpa only [zero_mul, one_mul, exchangeTorusShift_zero, add_zero, sub_zero, mul_one] using hD.deriv
    simp only [hy, true_and, hxDer, hyDer]
    exact hPair M hr hRad Z x y B dw hB (hRange _) fun j ↦ (hDw j).2
  · have hxZero (j : Fin 3) :
        deriv (fun t ↦ exchangeTorusPairTest M r Z (x + exchangeTorusShift M j t) y) 0 = 0 := by
      have hz : Z y = 0 := hZone y hy
      simp only [exchangeTorusPairTest, hz, zero_mul, deriv_const]
    have hyZero (j : Fin 3) :
        deriv (fun t ↦ exchangeTorusPairTest M r Z x (y + exchangeTorusShift M j t)) 0 = 0 := by
      have hC : Continuous (fun t ↦ y + exchangeTorusShift M j t) :=
        continuous_const.add ((continuous_localTorusPositionProject M).comp (continuous_id.smul continuous_const))
      have hShift : Tendsto (fun t ↦ y + exchangeTorusShift M j t) (𝓝 0) (𝓝 y) := by
        have hAt : Tendsto (fun t ↦ y + exchangeTorusShift M j t) (𝓝 0) (𝓝 (y + exchangeTorusShift M j 0)) :=
          hC.continuousAt
        simpa only [exchangeTorusShift_zero, add_zero] using hAt
      have hEq : (fun t ↦ exchangeTorusPairTest M r Z x (y + exchangeTorusShift M j t))
          =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [hShift.eventually (hClosed.isOpen_compl.mem_nhds hy)] with t ht
        have h := hZone (y + exchangeTorusShift M j t) ht
        simp [exchangeTorusPairTest, Z, h]
      rw [hEq.deriv_eq, deriv_const]
    simp [hy, hxZero, hyZero]

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- The actual open neighbourhood of one selected auxiliary target,
with both cross and same-auxiliary tests and the self-test removed. -/
def exchangeFillingNativeFullScreenPairPath (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M))
    (a : Fin Y.1) (i : Fin X.1 ⊕ Fin Y.1) (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (t : ℝ) : ℝ :=
  match i with
  | .inl i => exchangeFillingNativeCrossPairPath o p r ζ X Y i a k t
  | .inr b => if b = a then 0 else exchangeTorusPairTest M r (localExchangeAngle M p ζ)
      (Y.2 b + exchangeTorusShift M k.1 ((if k.2 = .inr b then 1 else 0) * t))
      (Y.2 a + exchangeTorusShift M k.1 ((if k.2 = .inr a then 1 else 0) * t))

/-- Full physical and auxiliary Cartesian gradient of the actual
ideal-input screen. -/
def exchangeFillingNativeFullScreenGradient (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) : ℝ :=
  ∑ a : Fin Y.1, ∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1),
    deriv (fun t ↦ exchangeScreenAngle Finset.univ
      (fun i ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a i k t)) 0 ^ 2

set_option maxHeartbeats 1050000 in
private theorem exchangeFillingNativeFullScreenAuxPairPath_sum (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M))
    (a b : Fin Y.1) (hb : b ≠ a) :
    (∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1),
      deriv (exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) k) 0 ^ 2) =
      ∑ j : Fin 3,
        ((deriv (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
          (Y.2 b + exchangeTorusShift M j t) (Y.2 a)) 0) ^ 2 +
        (deriv (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
          (Y.2 b) (Y.2 a + exchangeTorusShift M j t)) 0) ^ 2) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type]
  let f := deriv (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
    (Y.2 b + exchangeTorusShift M j t) (Y.2 a)) 0 ^ 2
  let g := deriv (fun t ↦ exchangeTorusPairTest M r (localExchangeAngle M p ζ)
    (Y.2 b) (Y.2 a + exchangeTorusShift M j t)) 0 ^ 2
  have hL (i : Fin X.1) :
      deriv (exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) (j, .inl i)) 0 ^ 2 = 0 := by
    change deriv (fun t ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) (j, .inl i) t) 0 ^ 2 = 0
    simp [exchangeFillingNativeFullScreenPairPath, hb]
  have hM (i : Fin Y.1) :
      deriv (exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) (j, .inr i)) 0 ^ 2 =
        (if i = b then f else 0) + (if i = a then g else 0) := by
    change deriv (fun t ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) (j, .inr i) t) 0 ^ 2 = _
    by_cases hib : i = b
    · subst i
      simp [exchangeFillingNativeFullScreenPairPath, hb, f]
    · by_cases hia : i = a
      · subst i
        simp [exchangeFillingNativeFullScreenPairPath, hb, hib, g]
      · simp [exchangeFillingNativeFullScreenPairPath, hb, hib, hia]
  simp_rw [hL, Finset.sum_const_zero, zero_add, hM, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

open private exchangeFillingNativeCrossPairPath_sum from BoseEinstein.ExchangeFillingNativeScreenGradient
open private sum_orderedPair_eq from BoseEinstein.ScatteringTrialWeylMarkedTuples

private theorem exchangeFillingNativeAuxCollisionCount_eq
    (W : Set (Torus L)) (V : Set (Torus M)) (r : ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) :
    let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
    let S := localExchangeCollisionRegion M V id (3 * r)
    exchangeScreenCollisionCount (fun _ : Fin Y.1 ↦ (Finset.univ : Finset (Fin X.1 ⊕ Fin Y.1)))
      (fun a i ↦ match i with
        | .inl i => (X.2 i, Y.2 a) ∈ R
        | .inr b => b ≠ a ∧ (Y.2 a, Y.2 b) ∈ S) =
      (localExchangeCrossCollision R (X, Y) + localExchangeAuxCollision S Y).toReal := by
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  let S := localExchangeCollisionRegion M V id (3 * r)
  let c (a : Fin Y.1) (i : Fin X.1 ⊕ Fin Y.1) : Prop := match i with
    | .inl i => (X.2 i, Y.2 a) ∈ R
    | .inr b => b ≠ a ∧ (Y.2 a, Y.2 b) ∈ S
  have hENN :
      (∑ a, ∑ i, if c a i then (1 : ℝ≥0∞) else 0) =
        localExchangeCrossCollision R (X, Y) + localExchangeAuxCollision S Y := by
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp [c, localExchangeCrossCollision, indicator]
    · have hErase (a : Fin Y.1) :
          (∑ b : Fin Y.1, @ite ℝ≥0∞ (c a (.inr b)) (Classical.propDecidable _) 1 0) =
            ∑ b ∈ Finset.univ.erase a, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y.2 a, Y.2 b) := by
        rw [← Finset.filter_ne', Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = a <;> simp [c, hb, indicator]
      calc
        _ = ∑ a, ∑ b ∈ Finset.univ.erase a, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y.2 a, Y.2 b) :=
          Finset.sum_congr rfl (fun a _ ↦ hErase a)
        _ = _ := sum_orderedPair_eq _
  change (∑ a, ∑ i, if c a i then (1 : ℝ) else 0) = _
  rw [← hENN]
  have hTerm a i : (if c a i then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by split <;> simp
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr (fun i _ ↦ hTerm a i))]
  apply Finset.sum_congr rfl
  intro a _
  rw [ENNReal.toReal_sum (fun i _ ↦ hTerm a i)]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]

set_option maxHeartbeats 1500000 in
/-- Both actual ideal-input screen derivatives cost at most a uniform
inverse-square radius times the corresponding mixed and same-auxiliary
collision counts. -/
theorem exists_exchangeFillingNativeFullScreenGradient_le :
    ∃ C > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      {H δ r B : ℝ}, H ≤ L.val → H ≤ M.val → 0 < r → 6 * r < L.val → 6 * r < M.val → 3 * r < δ → 0 ≤ B →
      ∀ {ζ : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ smoothOrder ζ →
      Function.support ζ ⊆ localExchangeInset H δ →
      (∀ z, ζ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖fderiv ℝ ζ z‖ ≤ B / r) →
      ∀ (W : Set (Torus L)) (V : Set (Torus M)), IsClosed W → IsClosed V →
      (∀ x ∈ W, ∀ k, localExchangeLift L o x k ∈ Ioo 0 H) →
      (∀ x y, x ∉ W → exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0) →
      (∀ y ∉ V, localExchangeAngle M p ζ y = 0) →
      ∀ X Y,
        exchangeFillingNativeFullScreenGradient o p r ζ X Y ≤
          Real.pi ^ 2 * (6 * ((B + C) / r) ^ 2) *
            (localExchangeCrossCollision
              (localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)) (X, Y) +
              localExchangeAuxCollision (localExchangeCollisionRegion M V id (3 * r)) Y).toReal := by
  obtain ⟨C₁, hC₁, hCross⟩ := exists_exchangeFillingNativeCrossGradient_bound
  obtain ⟨C₂, hC₂, hAux⟩ := exists_exchangeFillingNativeAuxPairGradient_le
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun L M o p {H δ r B} hL hM hr hRadL hRadM hMargin
    hB {ζ} hζ hSupp hRange hGrad W V hClosedW hClosedV hInt hInactive hZone X Y ↦ ?_⟩
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  let S := localExchangeCollisionRegion M V id (3 * r)
  let c (a : Fin Y.1) (i : Fin X.1 ⊕ Fin Y.1) : Prop := match i with
    | .inl i => (X.2 i, Y.2 a) ∈ R
    | .inr b => b ≠ a ∧ (Y.2 a, Y.2 b) ∈ S
  let q := exchangeFillingNativeFullScreenPairPath o p r ζ X Y
  let dq a i k := deriv (q a i k) 0
  have hδ : 0 < δ := by linarith
  have hζ₁ : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hD a i k : HasDerivAt (q a i k) (dq a i k) 0 := by
    cases i with
    | inl i =>
      exact (differentiableAt_exchangeFillingCrossTorusPair_shift L M o p hδ hM hr hRadL hζ hSupp
        (X.2 i) (Y.2 a) k.1 (if k.2 = .inl i then 1 else 0) (if k.2 = .inr a then 1 else 0)).hasDerivAt
    | inr b =>
      by_cases hb : b = a
      · have hEq : q a (.inr b) k = fun _ ↦ 0 := by funext t; simp [q, exchangeFillingNativeFullScreenPairPath, hb]
        rw [hEq, show dq a (.inr b) k = 0 by rw [show dq a (.inr b) k = deriv (q a (.inr b) k) 0 from rfl, hEq, deriv_const]]
        exact hasDerivAt_const 0 0
      · obtain ⟨d, hd⟩ := hasDerivAt_exchangeFillingAuxPair_shift M p hM hδ hr hRadM hζ₁ hSupp
          (div_nonneg hB hr.le) hGrad (Y.2 b) (Y.2 a) k.1
          (if k.2 = .inr b then 1 else 0) (if k.2 = .inr a then 1 else 0)
        have hh : HasDerivAt (q a (.inr b) k) d 0 := by
          change HasDerivAt (fun t ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) k t) d 0
          simpa only [exchangeFillingNativeFullScreenPairPath, ite_eq_right hb] using hd
        exact hh.differentiableAt.hasDerivAt
  have hQ a i k : q a i k 0 ∈ Icc (0 : ℝ) 1 := by
    cases i with
    | inl i =>
      change exchangeFillingCrossTorusPairTest L M o p r ζ _ _ ∈ _
      simp only [mul_zero, exchangeTorusShift_zero, add_zero]
      have hZ := hRange (localExchangeLift M p (Y.2 a))
      have hP := exchangeTorusPairTest_mem_Icc L r (fun _ ↦ 1) (X.2 i)
        (localExchangeTransport M L p o (Y.2 a)) (by norm_num)
      change _ * _ ∈ _
      exact ⟨mul_nonneg hZ.1 hP.1, (mul_le_of_le_one_right hZ.1 hP.2).trans hZ.2⟩
    | inr b =>
      by_cases hb : b = a
      · simp [q, exchangeFillingNativeFullScreenPairPath, hb]
      · simp only [q, exchangeFillingNativeFullScreenPairPath, ite_eq_right hb, mul_zero,
          exchangeTorusShift_zero, add_zero]
        exact exchangeTorusPairTest_mem_Icc M r _ _ _ (hRange _)
  have hMono (D : ℝ) (hD : 0 ≤ D) (hLe : D ≤ C) (A : Prop) [Decidable A] :
      (if A then 6 * ((B + D) / r) ^ 2 else 0) ≤ if A then 6 * ((B + C) / r) ^ 2 else 0 := by
    by_cases hA : A
    · simp only [ite_eq_left hA]
      gcongr
    · simp [hA]
  have hLocal a i : (∑ k, dq a i k ^ 2) ≤ if c a i then 6 * ((B + C) / r) ^ 2 else 0 := by
    cases i with
    | inl i =>
      change (∑ k, deriv (exchangeFillingNativeCrossPairPath o p r ζ X Y i a k) 0 ^ 2) ≤ _
      rw [exchangeFillingNativeCrossPairPath_sum]
      have h := hCross L M o p hL hM hr hRadM hMargin hB hζ₁ hSupp hRange hGrad W hClosedW hInt hInactive
        (X.2 i) (Y.2 a)
      have hBnd := h.trans (hMono C₁ hC₁.le (le_max_left _ _)
        (X.2 i ∈ W ∧ torusDistance M (Y.2 a) (localExchangeTransport L M o p (X.2 i)) ≤ 3 * r))
      simpa only [c, R, localExchangeCollisionRegion, mem_ofPred_eq,
        torusDistance_comm M (localExchangeTransport L M o p (X.2 i)) (Y.2 a)] using hBnd
    | inr b =>
      by_cases hb : b = a
      · subst b
        have h0 k : dq a (.inr a) k = 0 := by
          change deriv (fun t ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr a) k t) 0 = 0
          simp [exchangeFillingNativeFullScreenPairPath]
        simp [h0, c]
      · change (∑ k, deriv (exchangeFillingNativeFullScreenPairPath o p r ζ X Y a (.inr b) k) 0 ^ 2) ≤ _
        rw [exchangeFillingNativeFullScreenAuxPairPath_sum o p r ζ X Y a b hb]
        have h := hAux M p hM hδ hr hRadM hB hζ₁ hSupp hRange hGrad V hClosedV hZone (Y.2 b) (Y.2 a)
        have hBnd := h.trans (hMono C₂ hC₂.le (le_max_right _ _)
          (Y.2 a ∈ V ∧ torusDistance M (Y.2 a) (Y.2 b) ≤ 3 * r))
        simpa [c, S, hb, localExchangeCollisionRegion] using hBnd
  have h := sum_exchangeScreenAngle_deriv_sq_le_collisionCount
    (fun _ : Fin Y.1 ↦ (Finset.univ : Finset (Fin X.1 ⊕ Fin Y.1))) q dq (fun _ ↦ 0) c
    (6 * ((B + C) / r) ^ 2) (fun a i k _ ↦ (hQ a i k).1) (fun a i k _ ↦ (hQ a i k).2)
    (fun a i k _ ↦ hD a i k) (fun a i _ ↦ hLocal a i)
  simpa only [exchangeFillingNativeFullScreenGradient, q, c, R, S,
    exchangeFillingNativeAuxCollisionCount_eq o p W V r X Y] using h

set_option maxHeartbeats 1100000 in
/-- The full gradient expression agrees exactly with the actual
native angle gradients when same-auxiliary screening is enabled. -/
theorem exchangeFillingNativeInputFullScreenGradient_eq (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) :
    let x := exchangeFillingNativeLabelInput X Y
    let θ := exchangeFillingNativeScreenAngle (ι := Fin X.1 ⊕ Fin Y.1) o p ζ r true
    (∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), ∑ a : Fin X.1 ⊕ Fin Y.1,
      exchangeFillingInputDirectionalDerivative k.2 k.1 (θ a) x ^ 2) =
      exchangeFillingNativeFullScreenGradient o p r ζ X Y := by
  let x := exchangeFillingNativeLabelInput X Y
  let θ := exchangeFillingNativeScreenAngle (ι := Fin X.1 ⊕ Fin Y.1) o p ζ r true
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
      exact exchangeFillingNativeScreenAngle_eq_zero_of_physical o p ζ r true _ _ (hL k i t)
    rw [hEq, deriv_const]
  have hAux (k : Fin 3 × (Fin X.1 ⊕ Fin Y.1)) (a : Fin Y.1) :
      exchangeFillingInputDirectionalDerivative k.2 k.1 (θ (.inr a)) x =
        deriv (fun t ↦ exchangeScreenAngle Finset.univ
          (fun i ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a i k t)) 0 := by
    unfold exchangeFillingInputDirectionalDerivative
    congr 1
    funext t
    unfold θ exchangeFillingNativeScreenAngle
    rw [hM]
    dsimp only
    congr 1
    funext i
    cases i with
    | inl i => simp [hL, exchangeFillingNativePairScreen, exchangeFillingNativeCrossPairPath,
        exchangeFillingNativeFullScreenPairPath]
    | inr b => simp [hM, exchangeFillingNativePairScreen, exchangeFillingNativeFullScreenPairPath]
  change (∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), ∑ a : Fin X.1 ⊕ Fin Y.1,
    exchangeFillingInputDirectionalDerivative k.2 k.1 (θ a) x ^ 2) = _
  calc
    _ = ∑ k : Fin 3 × (Fin X.1 ⊕ Fin Y.1), ∑ a : Fin Y.1,
        deriv (fun t ↦ exchangeScreenAngle Finset.univ
          (fun i ↦ exchangeFillingNativeFullScreenPairPath o p r ζ X Y a i k t)) 0 ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_sum_type]
      simp_rw [hPhys, hAux, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add]
    _ = _ := Finset.sum_comm

open private localExchangeCrossCollision_ne_top from BoseEinstein.ExchangeFillingScreeningCountsWave

private theorem localExchangeAuxCollision_ne_top {S : Set (Torus M × Torus M)}
    (Y : CoherentPositionConfiguration (Torus M)) : localExchangeAuxCollision S Y ≠ ⊤ := by
  unfold localExchangeAuxCollision coherentPositionFactorialObservable
  apply ENNReal.sum_ne_top.mpr
  intro e _
  by_cases h : (Y.2 (e 0), Y.2 (e 1)) ∈ S <;> simp [indicator, h]

set_option maxHeartbeats 1750000 in
/-- The actual ideal auxiliary Gibbs state yields the (O(r)) gradient
cost for the complete native screen, including encounters between
auxiliary particles in its collar. -/
theorem exists_lintegral_exchangeFillingNativeIdealScreenGradient_le :
    ∃ C₀ > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      (P : Measure (CoherentPositionConfiguration (Torus L))), ∀ [IsProbabilityMeasure P],
      ∀ {β μ H K r : ℝ} (hβ : 0 < β) (hμ : 0 < μ),
      H ≤ L.val → H ≤ M.val → 0 < K → 0 < r → 6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 →
      let Q := weylDisplacedThermalPosition M hβ hμ 0
      let b := massiveIdealBoxDensity M β μ
      let W := exchangeFillingNativeLowerScreenRegion o H K
      let V := exchangeFillingNativeLowerScreenRegion p H K
      (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r
        (canonicalExchangeLowerScreen H K) z.1 z.2) ∂P.prod Q) ≤
        ENNReal.ofReal (C₀ * r) *
          (ENNReal.ofReal b * (∫⁻ X, localExchangePositionCount W X ∂P) +
            ENNReal.ofReal (2 * b ^ 2) * volume V) := by
  obtain ⟨A, hA, hAgrad⟩ := exists_canonicalExchangeLowerScreen_fderiv_bound
  obtain ⟨B, hB, hBgrad⟩ := exists_exchangeFillingNativeFullScreenGradient_le
  let E := Real.pi ^ 2 * (6 * (A + B) ^ 2)
  let C₀ := 108 * Real.pi * E
  refine ⟨C₀, by positivity, fun L M o p P _ {β μ H K r} hβ hμ hL hM hK hr hRadL hRadM hSmall ↦ ?_⟩
  let Q := weylDisplacedThermalPosition M hβ hμ 0
  let b := massiveIdealBoxDensity M β μ
  let W := exchangeFillingNativeLowerScreenRegion o H K
  let V := exchangeFillingNativeLowerScreenRegion p H K
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  let S := localExchangeCollisionRegion M V id (3 * r)
  let ζ := canonicalExchangeLowerScreen H K
  have hW : IsClosed W := isClosed_exchangeFillingNativeLowerScreenRegion o hL hK
  have hV : IsClosed V := isClosed_exchangeFillingNativeLowerScreenRegion p hM hK
  have hMeas := measurable_localExchangeTransport L M o p
  have hInt (x : Torus L) (hx : x ∈ W) (k : Fin 3) : localExchangeLift L o x k ∈ Ioo 0 H := by
    have hZ : localExchangeLift L o x ∈ canonicalExchangeCollar H (K / 8) (6 * K) := hx
    obtain ⟨hA, hB⟩ := hZ.1 k (mem_univ k)
    exact ⟨by linarith, by linarith⟩
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeLowerCollar L M o p hL hM hK hr hSmall h).1
  have hZone (y : Torus M) (hy : y ∉ V) : localExchangeAngle M p ζ y = 0 := by
    by_contra h
    have hy' := support_canonicalExchangeLowerScreen_subset hK h
    apply hy
    refine ⟨?_, ?_⟩
    · intro k _
      obtain ⟨hLo, hHi⟩ := hy'.1 k (mem_univ k)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨k, hk⟩ := hy'.2
      exact ⟨k, hk.imp (fun hLo ↦ by linarith) (fun hHi ↦ by linarith)⟩
  have hGrad (z : Fin 3 → ℝ) : ‖fderiv ℝ ζ z‖ ≤ A / r :=
    (hAgrad H hK z).trans (div_le_div_of_nonneg_left hA.le hr (by linarith))
  have hScale : Real.pi ^ 2 * (6 * ((A + B) / r) ^ 2) = E / r ^ 2 := by unfold E; ring
  let g (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) :=
    localExchangeCrossCollision R z + localExchangeAuxCollision S z.2
  have hg : Measurable g :=
    (measurable_localExchangeCrossCollision (measurableSet_localExchangeCollisionRegion M hW.measurableSet hMeas _)).add
      ((measurable_localExchangeAuxCollision (measurableSet_localExchangeCollisionRegion M
        hV.measurableSet measurable_id _)).comp measurable_snd)
  have hPoint (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) :
      ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r ζ z.1 z.2) ≤
        ENNReal.ofReal (E / r ^ 2) * g z := by
    have h := hBgrad L M o p hL hM hr hRadL hRadM (by linarith : 3 * r < K / 4) hA.le
      (contDiff_canonicalExchangeLowerScreen H K) (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1)
      (canonicalExchangeLowerScreen_mem_Icc H K) hGrad W V hW hV hInt hInactive hZone z.1 z.2
    rw [hScale] at h
    have hFin : g z ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨localExchangeCrossCollision_ne_top R z, localExchangeAuxCollision_ne_top z.2⟩
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hFin]
  have hPairs := lintegral_localExchangeIdealScreenCollision_le M P hβ hμ hW.measurableSet hV.measurableSet
    hMeas (show 0 ≤ 3 * r by positivity)
  change (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r ζ z.1 z.2) ∂P.prod Q) ≤
    ENNReal.ofReal (C₀ * r) * _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (E / r ^ 2) * g z ∂P.prod Q := lintegral_mono hPoint
    _ = ENNReal.ofReal (E / r ^ 2) * ∫⁻ z, g z ∂P.prod Q := lintegral_const_mul _ hg
    _ ≤ ENNReal.ofReal (E / r ^ 2) * (ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) *
        (ENNReal.ofReal b * (∫⁻ X, localExchangePositionCount W X ∂P) + ENNReal.ofReal (2 * b ^ 2) * volume V)) := by
      gcongr
    _ = _ := by
      have hFactor : (E / r ^ 2) * (4 * Real.pi * (3 * r) ^ 3) = C₀ * r := by
        unfold C₀
        field_simp
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hFactor]

end
end BoseEinstein
