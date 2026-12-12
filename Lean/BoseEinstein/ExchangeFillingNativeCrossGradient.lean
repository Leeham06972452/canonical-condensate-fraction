import BoseEinstein.ExchangeFillingNativeRotationCost

/-! The actual native mixed screening gradient charges only close pairs. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

open private exchangeFillingZone_eventually_outside exchangeFillingZone_eq_zero_of_outside
  from BoseEinstein.ExchangeFillingNativeOneLabelExterior

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem exchangeFillingLocalLift_shift_eventually (L : SideLength) (o : Torus L)
    {H : ℝ} (hL : H ≤ L.val) (x : Torus L) (j : Fin 3)
    (hInt : ∀ k, localExchangeLift L o x k ∈ Ioo 0 H) :
    ∀ᶠ t in 𝓝 0, localExchangeLift L o (x + exchangeTorusShift L j t) =
        localExchangeLift L o x + t • (Pi.single j 1 : Fin 3 → ℝ) ∧
      x + exchangeTorusShift L j t ∈ localExchangeCell L o H := by
  let z := localExchangeLift L o x
  let Z (t : ℝ) := z + t • (Pi.single j 1 : Fin 3 → ℝ)
  have hZ : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have hNear (k : Fin 3) : ∀ᶠ t in 𝓝 0, Z t k ∈ Ioo 0 H := by
    have hC := (continuous_apply k).comp hZ
    have hAt : Tendsto (fun t ↦ Z t k) (𝓝 0) (𝓝 (z k)) := by
      have h := hC.continuousAt (x := 0)
      change Tendsto (fun t ↦ Z t k) (𝓝 0) (𝓝 (Z 0 k)) at h
      simpa [Z] using h
    exact hAt.eventually (Ioo_mem_nhds (hInt k).1 (hInt k).2)
  filter_upwards [eventually_all.2 hNear] with t ht
  have hC : Z t ∈ localHalfOpenCube 0 H := fun k _ ↦
    ⟨(ht k).1.le, by simpa only [Pi.zero_apply, zero_add] using (ht k).2⟩
  have hProj : localExchangeProject L o (Z t) = x + exchangeTorusShift L j t := by
    unfold Z exchangeTorusShift
    have hh := localExchangeProject_lift L o x
    unfold localExchangeProject at hh ⊢
    rw [localTorusPositionProject_add, ← hh, add_right_comm]
  have hLift : localExchangeLift L o (x + exchangeTorusShift L j t) = Z t := by
    rw [← hProj, localExchangeLift_project L o (Z t) (localExchange_cube_subset hL hC)]
  refine ⟨hLift, ?_⟩
  change localExchangeLift L o (x + exchangeTorusShift L j t) ∈ localHalfOpenCube 0 H
  rwa [hLift]

private theorem exchangeFillingLocalTransport_shift_eventually (L M : SideLength) (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (x : Torus L) (j : Fin 3)
    (hInt : ∀ k, localExchangeLift L o x k ∈ Ioo 0 H) :
    ∀ᶠ t in 𝓝 0, localExchangeTransport L M o p (x + exchangeTorusShift L j t) =
      localExchangeTransport L M o p x + exchangeTorusShift M j t ∧
      x + exchangeTorusShift L j t ∈ localExchangeCell L o H := by
  filter_upwards [exchangeFillingLocalLift_shift_eventually L o hL x j hInt] with t ht
  refine ⟨?_, ht.2⟩
  simp only [localExchangeTransport, Function.comp_apply, ht.1]
  simp only [localExchangeProject, exchangeTorusShift, localTorusPositionProject_add, add_right_comm]

/-- Native zone derivatives have the same directional bound as the
Cartesian cutoff, also at points outside its compact chart support. -/
theorem exists_hasDerivAt_exchangeFillingZone (L : SideLength) (o : Torus L)
    {H δ B : ℝ} (hL : H ≤ L.val) (hδ : 0 < δ) (hB : 0 ≤ B)
    {ζ : (Fin 3 → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    (hGrad : ∀ z, ‖fderiv ℝ ζ z‖ ≤ B) (x : Torus L) (j : Fin 3) :
    ∃ d, HasDerivAt (fun t ↦ localExchangeAngle L o ζ (x + exchangeTorusShift L j t)) d 0 ∧ |d| ≤ B := by
  by_cases hZ : x ∈ localExchangeProject L o '' localExchangeInset H δ
  · obtain ⟨z, hz, rfl⟩ := hZ
    have hCube := localExchange_cube_subset hL (localExchangeInset_subset hδ hz)
    have hInt (k : Fin 3) : localExchangeLift L o (localExchangeProject L o z) k ∈ Ioo 0 H := by
      rw [localExchangeLift_project L o z hCube]
      exact ⟨hδ.trans_le (hz k (mem_univ k)).1, (hz k (mem_univ k)).2.trans_lt (by linarith)⟩
    let v : Fin 3 → ℝ := Pi.single j 1
    have hA : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
    have hF : HasFDerivAt ζ (fderiv ℝ ζ z) (z + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hζ.differentiable (by norm_num) z).hasFDerivAt
    refine ⟨fderiv ℝ ζ z v, (hF.comp_hasDerivAt 0 hA).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [exchangeFillingLocalLift_shift_eventually L o hL (localExchangeProject L o z) j hInt]
        with t ht
      simp only [Function.comp_apply, localExchangeAngle, ht.1, localExchangeLift_project L o z hCube, v]
    · have h := (fderiv ℝ ζ z).le_opNorm v
      simpa only [v, Real.norm_eq_abs, Pi.norm_single, abs_one, mul_one] using h.trans
        (by simpa only [v, Pi.norm_single, norm_one, mul_one] using hGrad z)
  · refine ⟨0, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_,
      by simpa only [abs_zero] using hB⟩
    filter_upwards [exchangeFillingZone_eventually_outside L o hZ j] with t ht
    exact exchangeFillingZone_eq_zero_of_outside L o hSupp ht

set_option maxHeartbeats 1150000 in
/-- The exact native mixed pair derivatives satisfy a six-component
gradient bound supported on the same auxiliary-distance collision
region as the discarded-count estimate. -/
theorem exists_exchangeFillingNativeCrossGradient_bound :
    ∃ C > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      {H δ r B : ℝ}, H ≤ L.val → H ≤ M.val → 0 < r → 6 * r < M.val →
      3 * r < δ → 0 ≤ B →
      ∀ {ζ : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ 1 ζ →
      Function.support ζ ⊆ localExchangeInset H δ →
      (∀ z, ζ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖fderiv ℝ ζ z‖ ≤ B / r) →
      ∀ (W : Set (Torus L)), IsClosed W →
      (∀ x ∈ W, ∀ k, localExchangeLift L o x k ∈ Ioo 0 H) →
      (∀ x y, x ∉ W → exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0) →
      ∀ (x : Torus L) (y : Torus M),
      (∑ j : Fin 3,
        ((deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ (x + exchangeTorusShift L j t) y) 0) ^ 2 +
        (deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ x (y + exchangeTorusShift M j t)) 0) ^ 2)) ≤
        if x ∈ W ∧ torusDistance M y (localExchangeTransport L M o p x) ≤ 3 * r then
          6 * ((B + C) / r) ^ 2 else 0 := by
  obtain ⟨C, hC, hPair⟩ := exists_exchangeTorusPairTest_gradient_bound
  refine ⟨C, hC, fun L M o p {H δ r B} hL hM hr hRad hMargin hB
    {ζ} hζ hSupp hRange hGrad W hClosed hInt hInactive x y ↦ ?_⟩
  let Z := localExchangeAngle M p ζ
  let xM := localExchangeTransport L M o p x
  by_cases hx : x ∈ W
  · have hChart : x ∈ localExchangeCell L o H := fun k _ ↦
      ⟨(hInt x hx k).1.le, by simpa only [Pi.zero_apply, zero_add] using (hInt x hx k).2⟩
    have hDer (j : Fin 3) := exists_hasDerivAt_exchangeFillingZone M p hM (by linarith : 0 < δ)
      (div_nonneg hB hr.le) hζ hSupp hGrad y j
    choose dw hDw using hDer
    have hxDer (j : Fin 3) :
        deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ (x + exchangeTorusShift L j t) y) 0 =
          Z y * torusVacancyPartial M r 0 j (y - xM) := by
      have h0 : HasDerivAt (fun t ↦ Z (y + exchangeTorusShift M j (0 * t))) 0 0 := by
        simpa only [zero_mul, exchangeTorusShift_zero, add_zero] using hasDerivAt_const (0 : ℝ) (Z y)
      have hD := hasDerivAt_exchangeTorusPairTest M hr hRad Z xM y j 1 0 0 h0
      have hEq : (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ (x + exchangeTorusShift L j t) y)
          =ᶠ[𝓝 0] fun t ↦ exchangeTorusPairTest M r Z (xM + exchangeTorusShift M j (1 * t))
            (y + exchangeTorusShift M j (0 * t)) := by
        filter_upwards [exchangeFillingLocalTransport_shift_eventually L M o p hL x j (hInt x hx)] with t ht
        rw [exchangeFillingCrossTorusPairTest_eq_auxiliaryTest L M o p hL hM hr hMargin hSupp ht.2,
          ht.1, one_mul, zero_mul, exchangeTorusShift_zero, add_zero]
      rw [hEq.deriv_eq, hD.deriv]
      ring
    have hyDer (j : Fin 3) :
        deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ x (y + exchangeTorusShift M j t)) 0 =
          dw j * (1 - torusVacancyCutoff M r 0 (y - xM)) -
            Z y * torusVacancyPartial M r 0 j (y - xM) := by
      have h0 : HasDerivAt (fun t ↦ Z (y + exchangeTorusShift M j (1 * t))) (dw j) 0 := by
        simpa only [one_mul] using (hDw j).1
      have hD := hasDerivAt_exchangeTorusPairTest M hr hRad Z xM y j 0 1 (dw j) h0
      simp_rw [exchangeFillingCrossTorusPairTest_eq_auxiliaryTest L M o p hL hM hr hMargin hSupp hChart]
      simpa only [zero_mul, one_mul, exchangeTorusShift_zero, add_zero, sub_zero, mul_one] using hD.deriv
    simp_rw [hxDer, hyDer]
    simp only [hx, true_and]
    exact hPair M hr hRad Z xM y B dw hB (hRange _) (fun j ↦ (hDw j).2)
  · have hxZero (j : Fin 3) :
        deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ (x + exchangeTorusShift L j t) y) 0 = 0 := by
      have hC : Continuous (fun t ↦ x + exchangeTorusShift L j t) :=
        continuous_const.add ((continuous_localTorusPositionProject L).comp (continuous_id.smul continuous_const))
      have hShift : Tendsto (fun t ↦ x + exchangeTorusShift L j t) (𝓝 0) (𝓝 x) := by
        have hAt : Tendsto (fun t ↦ x + exchangeTorusShift L j t) (𝓝 0) (𝓝 (x + exchangeTorusShift L j 0)) :=
          hC.continuousAt
        simpa only [exchangeTorusShift_zero, add_zero] using hAt
      have hEq : (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ (x + exchangeTorusShift L j t) y)
          =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [hShift.eventually (hClosed.isOpen_compl.mem_nhds hx)] with t ht
        exact hInactive _ _ ht
      rw [hEq.deriv_eq, deriv_const]
    have hyZero (j : Fin 3) :
        deriv (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ x (y + exchangeTorusShift M j t)) 0 = 0 := by
      simp_rw [hInactive x _ hx, deriv_const]
    simp [hx, hxZero, hyZero]

/-- The periodic native mixed pair is differentiable when either or
both of its endpoints move along prescribed Cartesian directions. -/
theorem differentiableAt_exchangeFillingCrossTorusPair_shift (L M : SideLength)
    (o : Torus L) (p : Torus M) {H δ r : ℝ}
    (hδ : 0 < δ) (hM : H ≤ M.val) (hr : 0 < r) (hL : 6 * r < L.val)
    {ζ : (Fin 3 → ℝ) → ℝ} (hζ : ContDiff ℝ smoothOrder ζ)
    (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    (x : Torus L) (y : Torus M) (j : Fin 3) (dx dy : ℝ) :
    DifferentiableAt ℝ (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
      (x + exchangeTorusShift L j (dx * t)) (y + exchangeTorusShift M j (dy * t))) 0 := by
  let X (t : ℝ) := localExchangeLift L o x + (dx * t) • (Pi.single j (1 : ℝ))
  let Y (t : ℝ) := localExchangeLift M p y + (dy * t) • (Pi.single j (1 : ℝ))
  have hX : ContDiff ℝ smoothOrder X := contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hY : ContDiff ℝ smoothOrder Y := contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hProj (S : SideLength) (c : Torus S) (u : Torus S) (d t : ℝ) :
      localExchangeProject S c (localExchangeLift S c u + (d * t) • (Pi.single j (1 : ℝ))) =
        u + exchangeTorusShift S j (d * t) := by
    have h := localExchangeProject_lift S c u
    unfold localExchangeProject at h ⊢
    rw [localTorusPositionProject_add, add_right_comm, h, exchangeTorusShift]
  have h := (contDiff_exchangeFillingCrossTorusPairTest L M o p hδ hM hr hL hζ hSupp).comp
    (hX.prodMk hY)
  have hEq : (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
      (x + exchangeTorusShift L j (dx * t)) (y + exchangeTorusShift M j (dy * t))) =
      (fun t ↦ exchangeFillingCrossTorusPairTest L M o p r ζ
        (localExchangeProject L o (X t)) (localExchangeProject M p (Y t))) := by
    funext t
    rw [show localExchangeProject L o (X t) = _ from hProj L o x dx t,
      show localExchangeProject M p (Y t) = _ from hProj M p y dy t]
  rw [hEq]
  exact h.differentiable (by simp) 0

end
end BoseEinstein
