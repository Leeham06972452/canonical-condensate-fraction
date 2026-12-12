import BoseEinstein.SparseProbeTorusContactLimit
import BoseEinstein.SparseProbeWholePeriodCoarseGain

/-! Continuous equal-phase contact in a single physical warm direct arm. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

private def sparseProbeBridgeCoordinates (ω : Fin 3 → Wiener.Noise) : Bridge.Noise :=
  fun j ↦ bridge (ω j)

private theorem sparseProbeBridgeCoordinates_preserving :
    MeasurePreserving sparseProbeBridgeCoordinates (Measure.pi fun _ : Fin 3 ↦ Wiener.law) Bridge.law := by
  refine ⟨Measurable.of_eval fun j ↦ measurable_bridge.comp (measurable_pi_apply j), ?_⟩
  unfold sparseProbeBridgeCoordinates Bridge.law
  rw [Measure.pi_map_pi (fun _ ↦ measurable_bridge.aemeasurable)]
  rfl

private theorem sparseProbe_torusDistance_project_sub (L : SideLength) (x y : Point) :
    torusDistance L (localTorusPositionProject L x) (localTorusPositionProject L y) =
      torusDistance L (localTorusPositionProject L (x - y)) 0 := by
  unfold BoseEinstein.torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [localTorusPositionProject_sub, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, dist_zero_right]

private theorem sparseProbe_binTime_gap (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ)) (q : Time) :
    (sparseProbeBridgeBinTime t₀ t₁ ht q : ℝ) -
      (sparseProbeBridgeBinTime s₀ s₁ hs q : ℝ) = (t₀ : ℝ) - (s₀ : ℝ) := by
  change ((1 - (q : ℝ)) * (t₀ : ℝ) + (q : ℝ) * (t₁ : ℝ)) -
    ((1 - (q : ℝ)) * (s₀ : ℝ) + (q : ℝ) * (s₁ : ℝ)) = _
  linear_combination -(q : ℝ) * hSize

private theorem sparseProbe_leg_bin_difference (t : ℝ) (u v : Point) (β : Bridge.Noise)
    (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ)) (q : Time)
    (hTime : 0 < t) :
    Bridge.leg t u v β (sparseProbeBridgeBinTime t₀ t₁ ht q) -
      Bridge.leg t u v β (sparseProbeBridgeBinTime s₀ s₁ hs q) =
      Real.sqrt (2 * t) • ((((t₀ : ℝ) - (s₀ : ℝ)) / Real.sqrt (2 * t)) • (v - u) +
        (fun j ↦ β j (sparseProbeBridgeBinTime t₀ t₁ ht q) -
          β j (sparseProbeBridgeBinTime s₀ s₁ hs q))) := by
  funext j
  let q₀ := sparseProbeBridgeBinTime s₀ s₁ hs q
  let q₁ := sparseProbeBridgeBinTime t₀ t₁ ht q
  let a := Real.sqrt (2 * t)
  have ha : a ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  change ((1 - (q₁ : ℝ)) * u j + (q₁ : ℝ) * v j + a * β j q₁) -
    ((1 - (q₀ : ℝ)) * u j + (q₀ : ℝ) * v j + a * β j q₀) =
    a * ((((t₀ : ℝ) - (s₀ : ℝ)) / a) * (v j - u j) + (β j q₁ - β j q₀))
  have hGap : (q₁ : ℝ) - (q₀ : ℝ) = (t₀ : ℝ) - (s₀ : ℝ) :=
    sparseProbe_binTime_gap s₀ s₁ t₀ t₁ hs ht hSize q
  rw [← hGap]
  field_simp
  ring

/-- Continuous contact between equally phased bins in a direct physical
arm, in anchor-to-root orientation. -/
def sparseProbePhysicalSameArmHit (L : SideLength) (t : ℝ) (u v : Point)
    (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁) (r : ℝ) : Set Bridge.Noise :=
  {β | ∃ q : Time, torusDistance L
    (openArmPinnedSamplePath L t (u, v, β) (sparseProbeBridgeBinTime t₀ t₁ ht q) 0)
    (openArmPinnedSamplePath L t (u, v, β) (sparseProbeBridgeBinTime s₀ s₁ hs q) 0) ≤ r}

set_option maxHeartbeats 350000 in
theorem measurableSet_sparseProbePhysicalSameArmHit (L : SideLength) (t : ℝ) (u v : Point)
    (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁) (r : ℝ) :
    MeasurableSet (sparseProbePhysicalSameArmHit L t u v s₀ s₁ t₀ t₁ hs ht r) := by
  let z (s t' : Time) (hst : s ≤ t') (p : Bridge.Noise × Time) :=
    localTorusPositionProject L (Bridge.leg t u v p.1 (sparseProbeBridgeBinTime s t' hst p.2))
  have hz (s t' : Time) (hst : s ≤ t') : Continuous (z s t' hst) := by
    unfold z
    apply (continuous_localTorusPositionProject L).comp
    let f : Bridge.Noise × Time → C(Time, Point) × Time :=
      fun p ↦ (Bridge.leg t u v p.1, sparseProbeBridgeBinTime s t' hst p.2)
    have hf : Continuous f := ((Bridge.leg_continuous t u v).comp continuous_fst).prodMk
      ((sparseProbeBridgeBinTime s t' hst).continuous.comp continuous_snd)
    change Continuous ((fun p : C(Time, Point) × Time ↦ p.1 p.2) ∘ f)
    exact continuous_eval.comp hf
  let F : Bridge.Noise × Time → Torus L × Torus L := fun p ↦ (z t₀ t₁ ht p, z s₀ s₁ hs p)
  have hzT : Continuous F :=
    (hz t₀ t₁ ht).prodMk (hz s₀ s₁ hs)
  let D : Bridge.Noise × Time → ℝ := (fun p : Torus L × Torus L ↦ torusDistance L p.1 p.2) ∘ F
  have hD : Continuous D := (BoseEinstein.continuous_torusDistance L).comp hzT
  let A : Set (Bridge.Noise × Time) := {p | D p ≤ r}
  have hR : Continuous (fun _ : Bridge.Noise × Time ↦ r) := continuous_const
  have hClosed : IsClosed A := isClosed_le hD hR
  have hA : sparseProbePhysicalSameArmHit L t u v s₀ s₁ t₀ t₁ hs ht r = Prod.fst '' A := by
    ext β
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(β, q), ?_, rfl⟩
      change torusDistance L (z t₀ t₁ ht (β, q)) (z s₀ s₁ hs (β, q)) ≤ r
      rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply] at hq
      exact hq
    · rintro ⟨⟨β', q⟩, hq, rfl⟩
      refine ⟨q, ?_⟩
      rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply]
      change torusDistance L (z t₀ t₁ ht (β', q)) (z s₀ s₁ hs (β', q)) ≤ r at hq
      exact hq
  rw [hA]
  exact (isClosedMap_fst_of_compactSpace A hClosed).measurableSet

set_option maxHeartbeats 1200000 in
/-- Actual pinned-arm contact has the Gaussian per-bin bound up to a
single volume-vanishing tail, uniform when the centered pins are close. -/
theorem exists_sparseProbe_physicalSameArmHit_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {t : ℝ} (_hTime : 0 < t) (u v : Point)
      {H : ℝ}, ‖v - u‖ ≤ H * Real.sqrt (2 * t) →
      ∀ (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (_hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁),
        0 < (s₁ : ℝ) - (s₀ : ℝ) → (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ) →
        (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2 →
        ∀ {floor : ℝ}, 0 < floor →
          floor ≤ ((t₀ : ℝ) - (s₀ : ℝ)) * (1 - ((t₀ : ℝ) - (s₀ : ℝ))) - ((s₁ : ℝ) - (s₀ : ℝ)) →
        ∀ {r : ℝ}, 0 ≤ r → r / Real.sqrt (2 * t) ≤ R₀ * Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ)) →
        Bridge.law (sparseProbePhysicalSameArmHit L t u v s₀ s₁ t₀ t₁ hs ht r) ≤
          ENNReal.ofReal (C * (Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ)) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) +
          (Measure.pi fun _ : Fin 3 ↦ Wiener.law) {ω |
            L.val / 2 < Real.sqrt (2 * t) * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)} := by
  obtain ⟨C, hC, hHit⟩ := exists_sparseProbeSameArmBinHit_cubic_le hR₀
  refine ⟨C, hC, ?_⟩
  intro L t hTime u v H hPins s₀ s₁ t₀ t₁ hs hst ht hd hSize hSmall floor hFloor hScale r hr hR
  let a := Real.sqrt (2 * t)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  let shift : Point := (δ / a) • (v - u)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (hs.trans hst)
  have hδ₁ : δ ≤ 1 := by dsimp only [δ]; linarith only [t₀.property.2, s₀.property.1]
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hPins) ha
  have hShift : ‖shift‖ ≤ H := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hδ ha.le)]
    calc
      _ ≤ (δ / a) * (H * a) := mul_le_mul_of_nonneg_left hPins (div_nonneg hδ ha.le)
      _ = δ * H := by field_simp
      _ ≤ H := mul_le_of_le_one_left hH hδ₁
  rw [← sparseProbeBridgeCoordinates_preserving.map_eq,
    Measure.map_apply sparseProbeBridgeCoordinates_preserving.measurable
      (measurableSet_sparseProbePhysicalSameArmHit L t u v s₀ s₁ t₀ t₁ hs ht r)]
  have hPre : sparseProbeBridgeCoordinates ⁻¹' sparseProbePhysicalSameArmHit L t u v s₀ s₁ t₀ t₁ hs ht r =
      {ω : Fin 3 → Wiener.Noise | ∃ q : Time,
        torusDistance L (localTorusPositionProject L (a • (shift + (fun j ↦
          bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) -
            bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q))))) 0 ≤ a * (r / a)} := by
    ext ω
    simp only [Set.mem_preimage, sparseProbePhysicalSameArmHit, Set.mem_ofPred_eq, openArmPinnedSamplePath_apply]
    apply exists_congr
    intro q
    rw [sparseProbe_torusDistance_project_sub, sparseProbe_leg_bin_difference _ _ _ _ _ _ _ _ _ _ hSize q hTime,
      mul_div_cancel₀ _ ha.ne']
    rfl
  rw [hPre]
  exact (sparseProbe_sameArmBinTorusHit_le L s₀ s₁ t₀ t₁ hs ht shift hShift ha).trans <|
    add_le_add (hHit s₀ s₁ t₀ t₁ hs hst ht hd hSize hSmall hFloor hScale shift (div_nonneg hr ha.le) hR) le_rfl

end
end BoseEinstein
