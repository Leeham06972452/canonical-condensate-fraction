import BoseEinstein.CanonicalCloseMidpointCoefficients
import BoseEinstein.CanonicalMarkedColdVisitMajorant
import BoseEinstein.DeletionTransportArmGaussian
import BoseEinstein.MarkedLastAnnihilation

/-! # A localized free bridge majorant with the full thin-volume factor -/

namespace BoseEinstein

open MeasureTheory Set Function GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 650000

private theorem exists_freeTorusHeatKernel_near_le_broadened
    {t W : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (L : SideLength), t ≤ L.val ^ 2 → ∀ x z w : Torus L,
      torusDistance L z w ≤ W → freeTorusHeatKernel L t x z ≤ C * freeTorusHeatKernel L (4 * t) x w := by
  obtain ⟨D, hD, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let A := D / (Real.sqrt t) ^ 3
  let B := ((Real.sqrt (4 * Real.pi * (4 * t)))⁻¹) ^ 3
  let M := A / B * Real.exp (W ^ 2 / (8 * t))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, fun L hL x z w hNear ↦ ?_⟩
  have ht' : 0 < 4 * t := by positivity
  obtain ⟨lift, _, hLift, hLo⟩ := exists_deletionArmDirectGaussian_lift_le L (4 * t) x w
  let dx := torusDistance L x z
  let dw := torusDistance L x w
  have hU : freeTorusHeatKernel L t x z ≤ ENNReal.ofReal (A * Real.exp (-dx ^ 2 / (8 * t))) :=
    hHeat L ht hL x z
  have hL' : ENNReal.ofReal (B * Real.exp (-dw ^ 2 / (16 * t))) ≤ freeTorusHeatKernel L (4 * t) x w := by
    rw [deletionArmDirectGaussian_eq ht', hLift, show 4 * (4 * t) = 16 * t by ring] at hLo
    exact hLo
  have hTri : dw ≤ dx + W := (torusDistance_triangle L x z w).trans (add_le_add_right hNear dx)
  have hSq : dw ^ 2 ≤ 2 * dx ^ 2 + 2 * W ^ 2 := by
    have hw : 0 ≤ dw := Real.sqrt_nonneg _
    have h := pow_le_pow_left₀ hw hTri 2
    nlinarith only [h, sq_nonneg (dx - W)]
  have hExp : -dx ^ 2 / (8 * t) ≤ W ^ 2 / (8 * t) + -dw ^ 2 / (16 * t) := by
    field_simp [ht.ne']
    nlinarith only [hSq]
  have hFactor : A * Real.exp (-dx ^ 2 / (8 * t)) ≤ M * (B * Real.exp (-dw ^ 2 / (16 * t))) := by
    calc
      _ ≤ A * Real.exp (W ^ 2 / (8 * t) + -dw ^ 2 / (16 * t)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hA
      _ = M * (B * Real.exp (-dw ^ 2 / (16 * t))) := by
        unfold M
        rw [Real.exp_add]
        field_simp
  refine hU.trans ((ENNReal.ofReal_le_ofReal hFactor).trans ?_)
  rw [ENNReal.ofReal_mul hM]
  exact mul_le_mul' le_rfl hL'

private theorem setLIntegral_le_of_cell_volume_and_pairwise
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {S P : Set X}
    (hS : MeasurableSet S) (hP : MeasurableSet P) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {p C : ℝ≥0∞} (hMass : μ S ≤ p * μ P)
    (hPoint : ∀ x ∈ S, ∀ y ∈ P, f x ≤ C * g y) :
    (∫⁻ x in S, f x ∂μ) ≤ p * C * ∫⁻ y in P, g y ∂μ := by
  by_cases hZero : μ P = 0
  · have hS' : μ S = 0 := le_antisymm (by simpa only [hZero, mul_zero] using hMass) bot_le
    rw [Measure.restrict_eq_zero.mpr hS', lintegral_zero_measure]
    exact zero_le
  · have hPfin : μ P ≠ ∞ := measure_ne_top _ _
    have hInner (x : X) (hx : x ∈ S) : f x * μ P ≤ C * ∫⁻ y in P, g y ∂μ := by
      calc
        _ = ∫⁻ _y in P, f x ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ y in P, C * g y ∂μ := lintegral_mono_ae ((ae_restrict_mem hP).mono (hPoint x hx))
        _ = _ := lintegral_const_mul _ hg
    have hProduct : (∫⁻ x in S, f x ∂μ) * μ P ≤ (p * C * ∫⁻ y in P, g y ∂μ) * μ P := by
      rw [← lintegral_mul_const _ hf]
      calc
        _ ≤ ∫⁻ _x in S, C * ∫⁻ y in P, g y ∂μ ∂μ :=
          lintegral_mono_ae ((ae_restrict_mem hS).mono hInner)
        _ = (C * ∫⁻ y in P, g y ∂μ) * μ S := by rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := (mul_le_mul' le_rfl hMass).trans_eq (by ac_rfl)
    have hDiv := (ENNReal.le_div_iff_mul_le (.inl hZero) (.inl hPfin)).mpr hProduct
    rwa [ENNReal.mul_div_cancel_right hZero hPfin] at hDiv

private theorem lintegral_thinPartition_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] {U A : Set X} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (P : I → Set X) (hP : ∀ i, MeasurableSet (P i))
    (hDisj : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (hCover : (⋃ i, P i) = univ)
    (hActive : ∀ i, (U ∩ P i).Nonempty → P i ⊆ A) {p C : ℝ≥0∞}
    (hMass : ∀ i, μ (U ∩ P i) ≤ p * μ (P i)) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hPoint : ∀ i, ∀ x ∈ U ∩ P i, ∀ y ∈ P i, f x ≤ C * g y) :
    (∫⁻ z in U, f z ∂μ) ≤ p * C * ∫⁻ z in A, g z ∂μ := by
  let Q (i : I) := U ∩ P i
  let V (i : I) := A ∩ P i
  have hQ (i : I) : MeasurableSet (Q i) := hU.inter (hP i)
  have hV (i : I) : MeasurableSet (V i) := hA.inter (hP i)
  have hQDisj : Pairwise (Disjoint on Q) := fun _ _ h ↦ (hDisj h).mono inter_subset_right inter_subset_right
  have hVDisj : Pairwise (Disjoint on V) := fun _ _ h ↦ (hDisj h).mono inter_subset_right inter_subset_right
  have hQCover : (⋃ i, Q i) = U := by simp only [Q, ← inter_iUnion, hCover, inter_univ]
  have hVCover : (⋃ i, V i) = A := by simp only [V, ← inter_iUnion, hCover, inter_univ]
  have hBound (i : I) : (∫⁻ z in Q i, f z ∂μ) ≤ p * C * ∫⁻ z in V i, g z ∂μ := by
    by_cases hAct : (Q i).Nonempty
    · have hEq : V i = P i := inter_eq_right.mpr (hActive i hAct)
      rw [hEq]
      exact setLIntegral_le_of_cell_volume_and_pairwise μ (hQ i) (hP i) hf hg (hMass i) (hPoint i)
    · rw [Set.not_nonempty_iff_eq_empty.mp hAct, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
  rw [← hQCover, ← hVCover, lintegral_iUnion hQ hQDisj, lintegral_iUnion hV hVDisj, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hBound

private theorem measurable_midpointHeatProduct (L : SideLength) (l r : ℝ) (x y : Torus L) :
    Measurable (fun z : Torus L ↦ freeTorusHeatKernel L l x z * freeTorusHeatKernel L r z y) := by
  simp_rw [show ∀ z, freeTorusHeatKernel L r z y = freeTorusHeatKernel L r y z from
    fun z ↦ freeTorusHeatKernel_symm L r z y]
  exact (measurable_freeTorusHeatKernel_right L l x).mul (measurable_freeTorusHeatKernel_right L r y)

private theorem lintegral_thinMesh_midpoint_le {I : Type*} [Fintype I]
    (L : SideLength) {t W : ℝ} (C : ℝ≥0∞)
    (hKernel : ∀ x z w : Torus L, torusDistance L z w ≤ W →
      freeTorusHeatKernel L t x z ≤ C * freeTorusHeatKernel L (4 * t) x w)
    {U A : Set (Torus L)} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (P : I → Set (Torus L)) (hP : ∀ i, MeasurableSet (P i))
    (hDisj : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (hCover : (⋃ i, P i) = univ)
    (hDiam : ∀ i x y, x ∈ P i → y ∈ P i → torusDistance L x y ≤ W)
    (hActive : ∀ i, (U ∩ P i).Nonempty → P i ⊆ A) {p : ℝ≥0∞}
    (hMass : ∀ i, (volume : Measure (Torus L)) (U ∩ P i) ≤ p * (volume : Measure (Torus L)) (P i))
    (x y : Torus L) :
    (∫⁻ z in U, freeTorusHeatKernel L t x z * freeTorusHeatKernel L t z y) ≤
      p * C ^ 2 * ∫⁻ z in A, freeTorusHeatKernel L (4 * t) x z * freeTorusHeatKernel L (4 * t) z y := by
  refine lintegral_thinPartition_le volume hU hA P hP hDisj hCover hActive hMass
    (measurable_midpointHeatProduct L t t x y) (measurable_midpointHeatProduct L (4 * t) (4 * t) x y) ?_
  intro i z hz w hw
  have hDistance := hDiam i z w hz.2 hw
  have h₁ := hKernel x z w hDistance
  have h₂ := hKernel y z w hDistance
  rw [freeTorusHeatKernel_symm L t y z, freeTorusHeatKernel_symm L (4 * t) y w] at h₂
  exact (mul_le_mul' h₁ h₂).trans_eq (by rw [pow_two]; ac_rfl)

/-- The one-particle midpoint insertion is the restricted integral of
the two heat factors on the physical three-dimensional torus. -/
theorem bridgeEndpointKernel_closeProbeArcScore_eq_torusIntegral (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (p : LabelledEndpoints (b.withParticles 1))
    {U : Set (Torus b.side)} (hU : MeasurableSet U) (z : ℝ) :
    bridgeEndpointKernel (b.withParticles 1) (l + r) (fun ω ↦ ENNReal.ofReal
      (Real.exp (closeProbeArcScore b.side U (subperiodCutTime l r hl hr) z ω) - 1)) p =
      ENNReal.ofReal (Real.exp z - 1) * ∫⁻ y in U,
        freeTorusHeatKernel b.side l (p.1 0) y * freeTorusHeatKernel b.side r y (p.2 0) := by
  let L := b.side
  let F (y : Torus L) := freeTorusHeatKernel L l (p.1 0) y * freeTorusHeatKernel L r y (p.2 0)
  let c := ENNReal.ofReal (Real.exp z - 1)
  have hF : Measurable F := measurable_midpointHeatProduct L l r (p.1 0) (p.2 0)
  have hH : Measurable (fun y ↦ F y * U.indicator (fun _ ↦ c) y) :=
    hF.mul (measurable_const.indicator hU)
  rw [bridgeEndpointKernel_closeProbeArcScore_eq b hl hr p hU z]
  have hFree (t : ℝ) (e : LabelledEndpoints (b.withParticles 1)) :
      bridgeEndpointKernel (b.withParticles 1) t (fun _ ↦ 1) e =
        freeTorusHeatKernel L t (e.1 0) (e.2 0) := by
    rw [bridgeEndpointKernel_const_one_eq_prod]
    exact Fin.prod_univ_one _
  simp_rw [hFree]
  change (∫⁻ q : Configuration (b.withParticles 1), (fun y ↦ F y * U.indicator (fun _ ↦ c) y) (q 0)) = _
  rw [(measurePreserving_singletonConfiguration_apply (b.withParticles 1)).lintegral_comp hH]
  change (∫⁻ y, F y * U.indicator (fun _ ↦ c) y) = c * ∫⁻ y in U, F y
  have hEq (y : Torus L) : F y * U.indicator (fun _ ↦ c) y = U.indicator (fun y ↦ F y * c) y := by
    by_cases hy : y ∈ U <;> simp [hy]
  simp_rw [hEq]
  rw [lintegral_indicator hU, lintegral_mul_const c hF, mul_comm]

/-- A broadened positive heat majorant retains the entire selected
volume fraction in each parent cell. The constant is uniform in the box
and the probe realization at fixed short time and parent width bound. -/
theorem exists_bridgeEndpointKernel_thinCloseProbe_le_localizedHeat
    {t W : ℝ} (ht : 0 < t) (_hW : 0 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Box),
      t ≤ b.side.val ^ 2 → ∀ {U A : Set (Torus b.side)}, MeasurableSet U → IsOpen A →
      ∀ {I : Type} [Fintype I] (P : I → Set (Torus b.side)), (∀ i, MeasurableSet (P i)) →
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) → (⋃ i, P i) = univ →
      (∀ i x y, x ∈ P i → y ∈ P i → torusDistance b.side x y ≤ W) →
      (∀ i, (U ∩ P i).Nonempty → P i ⊆ A) → ∀ p : ℝ≥0∞,
      (∀ i, (volume : Measure (Torus b.side)) (U ∩ P i) ≤ p * (volume : Measure (Torus b.side)) (P i)) →
      ∀ d : Torus b.side → ℝ, (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) →
      ∀ (z : ℝ) (e : LabelledEndpoints (b.withParticles 1)),
        bridgeEndpointKernel (b.withParticles 1) (t + t) (fun ω ↦ ENNReal.ofReal
          (Real.exp (closeProbeArcScore b.side U (subperiodCutTime t t ht ht) z ω) - 1)) e ≤
        (ENNReal.ofReal (Real.exp z - 1) * p * C) *
          coldSingletonLocalizedHeatTest b (4 * t + 4 * t)
            (fun x ↦ Real.exp (-(2 * c) * d x ^ 2 / (4 * t + 4 * t))) e := by
  obtain ⟨D, hD, hKer⟩ := exists_freeTorusHeatKernel_near_le_broadened (W := W) ht
  obtain ⟨c, C, hc, hC, hVisit⟩ := exists_bridgeEndpointKernel_coldArcVisitWeight_le
  refine ⟨c, hc, D ^ 2 * C, ENNReal.mul_ne_top (ENNReal.pow_ne_top hD) hC.ne, ?_⟩
  intro b hSide U A hU hA I _ P hP hDisj hCover hDiam hActive p hMass d hd₀ hd z e
  let B := b.withParticles 1
  let T := 4 * t
  have hT : 0 < T := by positivity
  let f (ω : ConfigurationPath 1 b.side) : ℝ≥0∞ :=
    A.indicator (fun _ ↦ 1) (ω (subperiodCutTime T T hT hT) 0)
  have hMid : (∫⁻ y in A, freeTorusHeatKernel b.side T (e.1 0) y * freeTorusHeatKernel b.side T y (e.2 0)) =
      bridgeEndpointKernel B (T + T) f e := by
    have hLog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have hEq : (fun ω ↦ ENNReal.ofReal
        (Real.exp (closeProbeArcScore b.side A (subperiodCutTime T T hT hT) (Real.log 2) ω) - 1)) = f := by
      funext ω
      by_cases h : ω (subperiodCutTime T T hT hT) 0 ∈ A <;> norm_num [f, closeProbeArcScore, h, hLog]
    have h := bridgeEndpointKernel_closeProbeArcScore_eq_torusIntegral b hT hT e hA.measurableSet (Real.log 2)
    rw [hEq, hLog] at h
    norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, one_mul] at h
    exact h.symm
  have hWeight (ω : ConfigurationPath 1 b.side) : f ω ≤ coldArcVisitWeight b.side A 1 ω := by
    by_cases h : ω (subperiodCutTime T T hT hT) 0 ∈ A
    · have hV : ω ∈ coldArcVisit b.side A := ⟨_, h⟩
      simp [f, h, coldArcVisitWeight, hV]
    · simp [f, h]
  have hCompare : bridgeEndpointKernel B (T + T) f e ≤
      bridgeEndpointKernel B (T + T) (coldArcVisitWeight b.side A 1) e := by
    exact bridgeEndpointKernel_mono_weight B _ e hWeight
  rw [bridgeEndpointKernel_closeProbeArcScore_eq_torusIntegral b ht ht e hU z]
  refine (mul_le_mul' le_rfl (lintegral_thinMesh_midpoint_le b.side D (hKer b.side hSide)
    hU hA.measurableSet P hP hDisj hCover hDiam hActive hMass _ _)).trans ?_
  rw [hMid]
  have hLoc := hVisit b (add_pos hT hT) hA d hd₀ hd 1 e
  rw [one_mul] at hLoc
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hCompare.trans hLoc))).trans_eq (by
    dsimp only [T]
    ac_rfl)

end
end BoseEinstein
