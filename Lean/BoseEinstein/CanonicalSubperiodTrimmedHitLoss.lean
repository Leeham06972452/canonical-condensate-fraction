import BoseEinstein.CanonicalSubperiodTrimmedPathHits
import BoseEinstein.CanonicalSubperiodPathHitMoment
import BoseEinstein.DeletionTransportSubperiodTerminalIntensity

/-! # Terminal hit error for a variable trim -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

open private integral_bounded_on_liftedBranch
  from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Label" => Fin b.particles
local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "J" => CanonicalSubperiodFrozenStratum b
local notation "closed" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "path" => canonicalSubperiodPathSelectionPath b

include fill in
set_option maxHeartbeats 1700000 in
/-- The native hit error uses the exact physical loss from the stricter
lifted diameter cutoff at the specified trim. The selection loss is
still relative to the original local population. -/
theorem integral_abs_canonicalSubperiodTrimmedPathCellHitCount_sub_le
    (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2) {q : ℝ} (hq : 0 ≤ q)
    {m : ℕ} (hm : 0 < m) (site : Child m) (hClearance : clearance ≤ torusMeshWidth b.side m)
    {w : ℝ} (hw : 0 < w) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hCore : A ⊆ torusTrimmedMeshCell b.side site w) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    (target : ℝ) (P : Measure Paths) [IsProbabilityMeasure P]
    (hPath : MeasurePreserving path P closed)
    (hLoss : ∀ i : Label, (P.restrict {p | canonicalSubperiodPathSelectionLost b i p}).map path ≤
      ENNReal.ofReal (6 * q) • closed) :
    let V := (volume : Measure (Torus b.side)).real A
    let R := torusMeshWidth b.side m
    let a := subperiodTerminalTrimDiameter R w
    let D := canonicalSubperiodFreezeData b r R regularity clearance anchorCap visitorCap
    let B := {p : Lift | ¬D.SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site)}
    let δ := ∫ p, |canonicalTerminalCount b A (fun _ ↦ univ) p / V - target| ∂canonicalLoopMeasure b v T
    (∀ H : J → Lift → Prop, (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      {p | (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p = j.2.val},
      H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) →
    (∫ p, |canonicalSubperiodPathCellHitCount b hm site A p / V - target| ∂P) ≤
      2 * δ + canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
        (canonicalSubperiodTerminalDiameterLossAt b r a A p : ℝ) / V) +
      target * (closed).real B + (6 * q) * (target + δ) := by
  intro V R a D B δ hBranch
  let present (z : Lift) := localCellLabels A z.1.1.2
  let eligible := present ∘ path
  let short := canonicalSubperiodShortTerminalMarksAt b r a A ∘ path
  let hits := canonicalSubperiodPathHitLabels b hm site A
  let recorded (p : Paths) := Finset.univ.filter fun i ↦ canonicalSubperiodPathSelectionLost b i p
  let lost (p : Paths) := short p ∩ recorded p
  let large := canonicalSubperiodTerminalDiameterLossAt b r a A
  have hBad : MeasurableSet B :=
    (D.measurableSet_sitePass (torusMeshCenter b.side site)).compl.preimage
      (measurable_canonicalSubperiodFreezeSample b)
  have hBadP : MeasurableSet (path ⁻¹' B) := hPath.measurable hBad
  have hBAD : P.real (path ⁻¹' B) = (closed).real B := by
    rw [← hPath.map_eq, measureReal_def, measureReal_def, Measure.map_apply hPath.measurable hBad]
  have hElig : Measurable (fun p ↦ (eligible p).card) :=
    (measurable_localNumber hA).comp (measurable_fst.fst.snd.comp hPath.measurable)
  have hHit := measurable_canonicalSubperiodPathHitLabels_card b hm site hA
  have hLargeMeas : Measurable large :=
    measurable_canonicalSubperiodTerminalDiameterLossAt b r a hA
  have hDiam : Measurable (fun p ↦ (eligible p \ short p).card) := hLargeMeas.comp hPath.measurable
  have hRec : Measurable (fun p ↦ (lost p).card) := by
    apply measurable_openArmFinsetCount _
    intro i
    simp only [lost, short, recorded, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, ofPred_and]
    exact (hPath.measurable (measurableSet_mem_canonicalSubperiodShortTerminalMarksAt b r a hA i)).inter
      (measurableSet_canonicalSubperiodPathSelectionLost b i)
  have hSub := canonicalSubperiodTrimmedShortUnrecorded_subset_pathHitLabels_ae b v l hr regularity clearance
    anchorCap visitorCap baseline fill hm site hClearance hw hCore P hBranch
  have hSets : ∀ᵐ p ∂P, short p ⊆ eligible p ∧ hits p ⊆ eligible p ∧
      (p ∉ path ⁻¹' B → short p \ recorded p ⊆ hits p) := by
    filter_upwards [hSub] with p hp
    refine ⟨Finset.filter_subset _ _, canonicalSubperiodPathHitLabels_subset_local b hm site A p, ?_⟩
    intro hPass i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_sdiff.mp hi
    exact hp (not_not.mp hPass) i hi₁ (fun h ↦ hi₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hSupply : (∫ p, |((eligible p).card : ℝ) / V - target| ∂P) ≤ δ := by
    have hMeas : Measurable (fun z : Lift ↦ |(localNumber A z.1.1.2 : ℝ) / V - target|) :=
      (measurable_of_countable (fun n : ℕ ↦ |(n : ℝ) / V - target|)).comp
        ((measurable_localNumber hA).comp measurable_fst.fst.snd)
    have hMap := integral_map (μ := P) hPath.measurable.aemeasurable hMeas.aestronglyMeasurable
    rw [hPath.map_eq] at hMap
    exact hMap.symm.le.trans
      (integral_abs_canonicalSubperiodLocalDensity_sub_eq b v T hl hr hElapsed hA hVol target).le
  let d (p : Lift) := (large p : ℝ) / V
  have hd : Measurable d := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) / V)).comp hLargeMeas
  have hLarge :
      (∫ p, ((eligible p \ short p).card : ℝ) / V ∂P) ≤
        canonicalSubperiodBranchAverage b v T l hr (fun _ _ ↦ d) := by
    have hMap := integral_map (μ := P) hPath.measurable.aemeasurable hd.aestronglyMeasurable
    rw [hPath.map_eq] at hMap
    have hBound (p : Lift) : ‖d p‖ ≤ (b.particles : ℝ) / V := by
      change ‖(large p : ℝ) / V‖ ≤ _
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hVol.le)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b.particles))) hVol.le
    exact hMap.symm.le.trans
      (canonicalSubperiodBranchAverage_eq_integral b v T hr d
        (fun τ σ ↦ integral_bounded_on_liftedBranch b v hl hr τ σ hd hBound)).symm.le
  have hSelection :
      (∫ p, ((short p ∩ recorded p).card : ℝ) / V ∂P) ≤
        (6 * q) * ∫ p, ((eligible p).card : ℝ) / V ∂P := by
    let n (p : Lift) := ((present p).card : ℝ≥0∞)
    let x (p : Paths) := ((lost p).card : ℝ≥0∞)
    let _ : IsProbabilityMeasure closed := hPath.map_eq ▸
      (Measure.isProbabilityMeasure_map_iff hPath.measurable.aemeasurable).mpr inferInstance
    have hCut (z : Lift) : canonicalSubperiodShortTerminalMarksAt b r a A z ⊆
        canonicalSubperiodShortTerminalMarks b D A z := by
      intro i hi
      rw [← canonicalSubperiodShortTerminalMarksAt_eq b r R regularity clearance anchorCap visitorCap]
      obtain ⟨hMark, hShort⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hMark, fun d hd ↦ ?_⟩
      obtain ⟨s, u, hdu⟩ := hd
      exact hShort d ⟨s, u, (min_le_left (R / 8) (w * R / 2)).trans_lt hdu⟩
    have hDom (p : Paths) : lost p ⊆ canonicalSubperiodPathSelectionShortLoss b (r := r)
        R regularity clearance anchorCap visitorCap A p := by
      intro i hi
      obtain ⟨hLocal, hLost⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_filter.mpr ⟨hCut (path p) hLocal, (Finset.mem_filter.mp hLost).2⟩
    have hEN : (∫⁻ p, x p ∂P) ≤ ENNReal.ofReal (6 * q) * ∫⁻ p, n p ∂closed := by
      refine (lintegral_mono fun p ↦ Nat.cast_le.mpr (Finset.card_le_card (hDom p))).trans ?_
      refine (lintegral_canonicalSubperiodPathSelectionShortLoss_le b v T l hr R regularity clearance
        anchorCap visitorCap P hA hLoss).trans (mul_le_mul' le_rfl (lintegral_mono fun p ↦ ?_))
      change ((canonicalSubperiodShortTerminalMarks b D A p).card : ℝ≥0∞) ≤ (present p).card
      exact_mod_cast Finset.card_le_card (show canonicalSubperiodShortTerminalMarks b D A p ⊆ present p
        from Finset.filter_subset _ _)
    have hFinite : (∫⁻ p, n p ∂closed) ≠ ∞ := by
      have hBound : (∫⁻ p, n p ∂closed) ≤ ∫⁻ _ : Lift, (b.particles : ℝ≥0∞) ∂closed := by
        apply lintegral_mono
        intro p
        change ((present p).card : ℝ≥0∞) ≤ (b.particles : ℝ≥0∞)
        exact_mod_cast (Finset.card_le_univ (present p)).trans_eq (Fintype.card_fin b.particles)
      exact (hBound.trans_lt (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.natCast_lt_top _)).ne
    have hx : Measurable x := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
      hRec
    have hn : Measurable n := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
      ((measurable_localNumber hA).comp measurable_fst.fst.snd)
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinite) hEN
    have hxR := integral_toReal (μ := P) hx.aemeasurable
      (ae_of_all _ fun p ↦ ENNReal.natCast_lt_top (n := (lost p).card))
    have hnR := integral_toReal (μ := closed) hn.aemeasurable
      (ae_of_all _ fun p ↦ ENNReal.natCast_lt_top (n := (present p).card))
    have hq₀ : 0 ≤ 6 * q := by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀, ← hxR, ← hnR] at hReal
    simp only [x, n, ENNReal.toReal_natCast] at hReal
    have hM : Measurable (fun p : Lift ↦ ((present p).card : ℝ)) :=
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
        ((measurable_localNumber hA).comp measurable_fst.fst.snd)
    have hMap := integral_map (μ := P) hPath.measurable.aemeasurable hM.aestronglyMeasurable
    rw [hPath.map_eq] at hMap
    rw [hMap] at hReal
    change (∫ p, ((lost p).card : ℝ) / V ∂P) ≤ _
    simp only [integral_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hReal hVol.le
  have hBound := terminalRetainedCount_error_of_measured_losses P eligible short hits recorded (path ⁻¹' B)
    hBadP hVol (by positivity : 0 ≤ 6 * q) hElig hHit hDiam hRec hSets hSupply hLarge hSelection
  simpa only [hits, canonicalSubperiodPathCellHitCount_eq_card, hBAD] using hBound

end
end BoseEinstein
