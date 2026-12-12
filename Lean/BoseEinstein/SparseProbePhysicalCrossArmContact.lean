import BoseEinstein.SparseProbeCrossArmTorusLimit
import BoseEinstein.SparseProbePhysicalArmPhases

/-! Cross-arm contact under the actual independent pinned path measures. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private μ₃ from BoseEinstein.SparseProbeCrossArmBinContact
open private sparseProbe_crossArmEnvelope from BoseEinstein.SparseProbeCrossArmTorusLimit
open private sparseProbeBridgeCoordinates sparseProbeBridgeCoordinates_preserving
  from BoseEinstein.SparseProbePhysicalSameArmContact

noncomputable section

local notation "Noise₂" => ((Fin 3 → Wiener.Noise) × (Fin 3 → Wiener.Noise))

/-- Continuous cross-arm contact for two pinned paths and a specified
matching of positions within their two normalized bins. -/
def sparseProbePhysicalCrossArmHit (L : SideLength) (τ : ℝ) (u₁ v₁ u₂ v₂ : Point)
    (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w) (phase : C(Time, Time)) (r : ℝ) :
    Set (Bridge.Noise × Bridge.Noise) :=
  {β | ∃ q : Time, torusDistance L
    (openArmPinnedSamplePath L τ (u₁, v₁, β.1) (sparseProbeBridgeBinTime s v hsv q) 0)
    (openArmPinnedSamplePath L τ (u₂, v₂, β.2) (sparseProbeBridgeBinTime t w htw (phase q)) 0) ≤ r}

private theorem continuous_sparseProbe_binPosition (L : SideLength) (τ : ℝ) (u v : Point)
    (f : C(Time, Time)) :
    Continuous (fun p : Bridge.Noise × Time ↦ localTorusPositionProject L (Bridge.leg τ u v p.1 (f p.2))) := by
  let F : Bridge.Noise × Time → C(Time, Point) × Time := fun p ↦ (Bridge.leg τ u v p.1, f p.2)
  have hF : Continuous F := ((Bridge.leg_continuous τ u v).comp continuous_fst).prodMk
    (f.continuous.comp continuous_snd)
  exact (continuous_localTorusPositionProject L).comp (continuous_eval.comp hF)

set_option maxHeartbeats 500000 in
theorem measurableSet_sparseProbePhysicalCrossArmHit (L : SideLength) (τ : ℝ) (u₁ v₁ u₂ v₂ : Point)
    (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w) (phase : C(Time, Time)) (r : ℝ) :
    MeasurableSet (sparseProbePhysicalCrossArmHit L τ u₁ v₁ u₂ v₂ s v t w hsv htw phase r) := by
  let Ω := (Bridge.Noise × Bridge.Noise) × Time
  let F₁ (p : Bridge.Noise × Time) :=
    localTorusPositionProject L (Bridge.leg τ u₁ v₁ p.1 (sparseProbeBridgeBinTime s v hsv p.2))
  let F₂ (p : Bridge.Noise × Time) :=
    localTorusPositionProject L (Bridge.leg τ u₂ v₂ p.1 (((sparseProbeBridgeBinTime t w htw).comp phase) p.2))
  have hF₁ : Continuous F₁ := continuous_sparseProbe_binPosition L τ u₁ v₁ _
  have hF₂ : Continuous F₂ := continuous_sparseProbe_binPosition L τ u₂ v₂ _
  let A₁ (p : Ω) := (p.1.1, p.2)
  let A₂ (p : Ω) := (p.1.2, p.2)
  have hA₁ : Continuous A₁ := continuous_fst.fst.prodMk continuous_snd
  have hA₂ : Continuous A₂ := continuous_fst.snd.prodMk continuous_snd
  let F (p : Ω) : Torus L × Torus L := ((F₁ ∘ A₁) p, (F₂ ∘ A₂) p)
  have hF : Continuous F := (hF₁.comp hA₁).prodMk (hF₂.comp hA₂)
  let d : Ω → ℝ := (fun p : Torus L × Torus L ↦ torusDistance L p.1 p.2) ∘ F
  have hd : Continuous d := (BoseEinstein.continuous_torusDistance L).comp hF
  let A : Set Ω := {p | d p ≤ r}
  have hr : Continuous (fun _ : Ω ↦ r) := continuous_const
  have hClosed : IsClosed A := isClosed_le hd hr
  have hProj : sparseProbePhysicalCrossArmHit L τ u₁ v₁ u₂ v₂ s v t w hsv htw phase r = Prod.fst '' A := by
    ext β
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(β, q), ?_, rfl⟩
      rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply] at hq
      exact hq
    · rintro ⟨⟨β', q⟩, hq, rfl⟩
      refine ⟨q, ?_⟩
      rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply]
      exact hq
  rw [hProj]
  exact (isClosedMap_fst_of_compactSpace A hClosed).measurableSet

private def sparseProbeNormalizedCrossChord (a : ℝ) (x y : Point) (s t : Time) : Point :=
  ((1 - (s : ℝ)) / a) • x - ((1 - (t : ℝ)) / a) • y

private theorem norm_sparseProbeNormalizedCrossChord_le {a H : ℝ} (ha : 0 < a)
    (x y : Point) (hPins : ‖x‖ + ‖y‖ ≤ H * a) (s t : Time) :
    ‖sparseProbeNormalizedCrossChord a x y s t‖ ≤ H := by
  have h₁ : (1 - (s : ℝ)) / a ≤ 1 / a := div_le_div_of_nonneg_right
    (by linarith only [s.property.1]) ha.le
  have h₂ : (1 - (t : ℝ)) / a ≤ 1 / a := div_le_div_of_nonneg_right
    (by linarith only [t.property.1]) ha.le
  unfold sparseProbeNormalizedCrossChord
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr s.property.2) ha.le),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr t.property.2) ha.le)]
  calc
    _ ≤ 1 / a * ‖x‖ + 1 / a * ‖y‖ := add_le_add
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    _ = (‖x‖ + ‖y‖) / a := by ring
    _ ≤ H := (div_le_iff₀ ha).mpr hPins

private theorem sparseProbe_binTime_mem (s v : Time) (hsv : s ≤ v) (q : Time) :
    ((sparseProbeBridgeBinTime s v hsv q : Time) : ℝ) - (s : ℝ) ∈ Icc 0 ((v : ℝ) - (s : ℝ)) := by
  have h : (0 : ℝ) ≤ (v : ℝ) - (s : ℝ) := sub_nonneg.mpr hsv
  change (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (v : ℝ) - (s : ℝ) ∈ Icc 0 ((v : ℝ) - (s : ℝ))
  rw [show (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (v : ℝ) - (s : ℝ) =
    (q : ℝ) * ((v : ℝ) - (s : ℝ)) by ring]
  exact ⟨mul_nonneg q.property.1 h, mul_le_of_le_one_left h q.property.2⟩

private theorem norm_sparseProbeNormalizedCrossChord_drift_le {a H : ℝ} (ha : 0 < a)
    (x y : Point) (hPins : ‖x‖ + ‖y‖ ≤ H * a) (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w)
    (hSize : (v : ℝ) - (s : ℝ) = (w : ℝ) - (t : ℝ)) (p q : Time) :
    ‖sparseProbeNormalizedCrossChord a x y (sparseProbeBridgeBinTime s v hsv p)
      (sparseProbeBridgeBinTime t w htw q) - sparseProbeNormalizedCrossChord a x y s t‖ ≤
      H * ((v : ℝ) - (s : ℝ)) := by
  let s' := sparseProbeBridgeBinTime s v hsv p
  let t' := sparseProbeBridgeBinTime t w htw q
  let d := (v : ℝ) - (s : ℝ)
  have h₁ := sparseProbe_binTime_mem s v hsv p
  have h₂ := sparseProbe_binTime_mem t w htw q
  have hd : 0 ≤ d := sub_nonneg.mpr hsv
  have hDiff : sparseProbeNormalizedCrossChord a x y s' t' - sparseProbeNormalizedCrossChord a x y s t =
      (((t' : ℝ) - (t : ℝ)) / a) • y - (((s' : ℝ) - (s : ℝ)) / a) • x := by
    funext j
    unfold sparseProbeNormalizedCrossChord
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hDiff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg h₂.1 ha.le), abs_of_nonneg (div_nonneg h₁.1 ha.le)]
  have hp : ((s' : ℝ) - (s : ℝ)) / a ≤ d / a := div_le_div_of_nonneg_right h₁.2 ha.le
  have hq : ((t' : ℝ) - (t : ℝ)) / a ≤ d / a :=
    div_le_div_of_nonneg_right (h₂.2.trans_eq hSize.symm) ha.le
  calc
    _ ≤ d / a * ‖y‖ + d / a * ‖x‖ := add_le_add
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    _ = ((‖x‖ + ‖y‖) / a) * d := by ring
    _ ≤ H * d := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mpr hPins) hd

set_option maxHeartbeats 1300000 in
/-- Physical cross-arm contact under the two independent pinned laws.
The pins may use different windings of the same proposed root. -/
theorem exists_sparseProbe_physicalCrossArmHit_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {τ : ℝ}, 0 < τ →
      ∀ (u₁ v₁ u₂ v₂ : Point), localTorusPositionProject L v₁ = localTorusPositionProject L v₂ →
      ∀ {H : ℝ}, ‖u₁ - v₁‖ + ‖u₂ - v₂‖ ≤ H * Real.sqrt (2 * τ) →
      ∀ (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w),
        0 < (v : ℝ) - (s : ℝ) → (v : ℝ) - (s : ℝ) = (w : ℝ) - (t : ℝ) →
        (v : ℝ) - (s : ℝ) < 1 → ∀ (phase : C(Time, Time)) {floor : ℝ}, 0 < floor →
        floor ≤ (s : ℝ) * (1 - (v : ℝ)) / (1 - ((v : ℝ) - (s : ℝ))) →
        ∀ {r : ℝ}, 0 ≤ r →
        r / Real.sqrt (2 * τ) + H * ((v : ℝ) - (s : ℝ)) ≤ R₀ * Real.sqrt ((v : ℝ) - (s : ℝ)) →
        (Bridge.law.prod Bridge.law) (sparseProbePhysicalCrossArmHit L τ u₁ v₁ u₂ v₂ s v t w hsv htw phase r) ≤
          ENNReal.ofReal (C * (Real.sqrt ((v : ℝ) - (s : ℝ)) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) +
          (μ₃.prod μ₃) {ω | L.val / 2 < Real.sqrt (2 * τ) * (H + sparseProbe_crossArmEnvelope ω)} := by
  obtain ⟨C, hC, hBound⟩ := exists_sparseProbeCrossArmBinHit_cubic_le hR₀
  refine ⟨C, hC, ?_⟩
  intro L τ hτ u₁ v₁ u₂ v₂ hPin H hPins s v t w hsv htw hd hSize hd₁ phase floor hFloor hVar r hr hR
  let a := Real.sqrt (2 * τ)
  let chord := sparseProbeNormalizedCrossChord a (u₁ - v₁) (u₂ - v₂)
  let shift := chord s t
  let drift (q : Time) := chord (sparseProbeBridgeBinTime s v hsv q)
    (sparseProbeBridgeBinTime t w htw (phase q)) - shift
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hPins) ha
  have hChord (q : Time) : ‖shift + drift q‖ ≤ H := by
    unfold drift
    rw [add_sub_cancel]
    exact norm_sparseProbeNormalizedCrossChord_le ha _ _ hPins _ _
  have hDrift (q : Time) : ‖drift q‖ ≤ H * ((v : ℝ) - (s : ℝ)) :=
    norm_sparseProbeNormalizedCrossChord_drift_le ha _ _ hPins s v t w hsv htw hSize q (phase q)
  have hMeasure := sparseProbeBridgeCoordinates_preserving.prod sparseProbeBridgeCoordinates_preserving
  rw [← hMeasure.map_eq, Measure.map_apply hMeasure.measurable
    (measurableSet_sparseProbePhysicalCrossArmHit L τ u₁ v₁ u₂ v₂ s v t w hsv htw phase r)]
  have hPre : Prod.map sparseProbeBridgeCoordinates sparseProbeBridgeCoordinates ⁻¹'
      sparseProbePhysicalCrossArmHit L τ u₁ v₁ u₂ v₂ s v t w hsv htw phase r =
      {ω : Noise₂ | ∃ q : Time,
        torusDistance L (localTorusPositionProject L (a • (shift + drift q + (fun j ↦
          bridge (ω.1 j) (sparseProbeBridgeBinTime s v hsv q) -
            bridge (ω.2 j) (sparseProbeBridgeBinTime t w htw (phase q)))))) 0 ≤ a * (r / a)} := by
    ext ω
    simp only [Set.mem_preimage, sparseProbePhysicalCrossArmHit, Set.mem_ofPred_eq,
      openArmPinnedSamplePath_apply]
    apply exists_congr
    intro q
    rw [sparseProbe_torusDistance_center_commonPin _ _ _ _ _ hPin, mul_div_cancel₀ _ ha.ne']
    let s' := sparseProbeBridgeBinTime s v hsv q
    let t' := sparseProbeBridgeBinTime t w htw (phase q)
    have hZ : (Bridge.leg τ u₁ v₁ (sparseProbeBridgeCoordinates ω.1) s' - v₁) -
        (Bridge.leg τ u₂ v₂ (sparseProbeBridgeCoordinates ω.2) t' - v₂) =
      a • (shift + drift q + (fun j ↦ bridge (ω.1 j) s' - bridge (ω.2 j) t')) := by
      funext j
      simp only [drift, add_sub_cancel, chord, sparseProbeNormalizedCrossChord, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.add_apply]
      change (1 - (s' : ℝ)) * u₁ j + (s' : ℝ) * v₁ j + a * bridge (ω.1 j) s' - v₁ j -
        ((1 - (t' : ℝ)) * u₂ j + (t' : ℝ) * v₂ j + a * bridge (ω.2 j) t' - v₂ j) =
        a * ((1 - (s' : ℝ)) / a * (u₁ j - v₁ j) - (1 - (t' : ℝ)) / a * (u₂ j - v₂ j) +
          (bridge (ω.1 j) s' - bridge (ω.2 j) t'))
      field_simp
      ring
    change torusDistance L (localTorusPositionProject L
      ((Bridge.leg τ u₁ v₁ (sparseProbeBridgeCoordinates ω.1) s' - v₁) -
        (Bridge.leg τ u₂ v₂ (sparseProbeBridgeCoordinates ω.2) t' - v₂))) 0 ≤ r ↔ _
    rw [hZ]
  rw [hPre]
  exact (sparseProbe_crossArmBinTorusHit_le L s v t w hsv htw phase shift drift hChord ha).trans <|
    add_le_add (hBound s v t w hsv htw hd hSize hd₁ phase hFloor hVar shift drift
      (mul_nonneg hH hd.le) (div_nonneg hr ha.le) hDrift hR) le_rfl

end
end BoseEinstein
