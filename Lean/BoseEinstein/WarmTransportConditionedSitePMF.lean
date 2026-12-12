import BoseEinstein.WarmTransportPhysicalRouteMarks
import BoseEinstein.WarmTransportEndpointAtomBound
import BoseEinstein.DeletionTransportEndpointConditionedDraw
import BoseEinstein.WarmTransportRoundedCollision

/-! The actual measured warm label draw as a fixed-terminal PMF. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
attribute [local irreducible] warmTransportOrderedNormalizedUnary

variable {b : Box} {k m base depth : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "X" => Torus b.side
local notation "Label" => Fin (m + 1)
local notation "J" => Child (base ^ depth)
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "term" => s.warmTransportOrderedTerminalLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
local notation "weight" => s.warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance cap visitors fill
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill mark hRoot hFrozen

/-- The PMF is the actual measured label kernel at a fixed held record. -/
def warmTransportOrderedSitePMF (α : ℝ) (cell terminal : J → Set X) (hCell : ∀ j, MeasurableSet (cell j))
    (first last : J) (hα : 0 ≤ α) (a : Held) (j : J) : PMF Label :=
  let site := s.warmTransportOrderedSiteLabelKernel (base := base) (depth := depth) t mark hRoot hFrozen
    v r reg clearance cap visitors fill α cell terminal hCell first last j
  letI : IsMarkovKernel site := s.isMarkovKernel_warmTransportOrderedSiteLabelKernel
    (base := base) (depth := depth) t mark hRoot hFrozen v r reg clearance cap visitors fill
    α cell terminal hCell first last hα j
  PMF.ofFinset (fun i ↦ site a {i}) Finset.univ
    (by rw [sum_measure_singleton, Finset.coe_univ, measure_univ])
    (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

variable (α : ℝ) (cell terminal : Child (base ^ depth) → Set (Torus b.side))
  (hCell : ∀ j, MeasurableSet (cell j)) (first last : Child (base ^ depth))

local notation "siteKernel" => s.warmTransportOrderedSiteLabelKernel (base := base) (depth := depth) t mark hRoot hFrozen
  v r reg clearance cap visitors fill α cell terminal hCell first last

local notation "draw" => s.warmTransportOrderedSitePMF (base := base) (depth := depth) t mark hRoot hFrozen v r reg clearance cap visitors fill
  α cell terminal hCell first last

theorem warmTransportOrderedSitePMF_toMeasure (hα : 0 ≤ α) (a : Held) (j : J) :
    (draw hα a j).toMeasure = siteKernel j a := by
  apply Measure.ext_of_singleton
  intro i
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  rfl

theorem warmTransportOrderedSitePMF_support (hα : 0 ≤ α) (a : Held) (j : J) (i : Label) :
    i ∈ (draw hα a j).support ↔ 0 < siteKernel j a {i} := by
  rw [PMF.mem_support_iff, pos_iff_ne_zero]
  rfl

/-- On the actual mesh the measured unary terminal sampler and the
uniform interior sampler satisfy the fixed-hinge support and atom bounds.
The outside terminal can be any positive-volume rounded terminal cube. -/
theorem warmTransportRoundedConditionedSitePMF_properties
    (a : Held) (hm : 0 < base ^ depth) (hWidth : r = torusMeshWidth b.side (base ^ depth))
    {nominal η β βMin t₀ quota δ γ : ℝ} (hNominal : 0 < nominal) (hr : nominal ≤ r)
    (hη : 0 < η) (hβMin : 0 < βMin) (hβ : βMin ≤ β) (ht₀ : 0 < t₀) (hTime : β ≤ t₀ * r ^ 2)
    (hQuota : 0 < quota) (hδ : 0 < δ) (hγ : 0 < γ)
    (start finish : J) (region : J → Set X)
    (hVolume : ∀ j, j = start ∨ j = finish → γ * r ^ 3 ≤ (volume : Measure X).real (region j))
    (hUnit : ∀ i, (∫ z, norm i (a, z)) = 1)
    (hInt : ∀ i, Integrable (fun z ↦ norm i (a, z)) volume) :
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let cell := torusMeshCell b.side (m := base ^ depth)
    let house := fun i ↦ torusRouteHome b.side hm (anchor a i)
    let eligible := fun j ↦ labels (cell j) a
    let c := η * βMin / (3 * t₀)
    let atom := max (2 / (quota * c)) (2 / (δ * (γ * c)))
    let hα : 0 ≤ α := div_nonneg hη.le (Nat.cast_nonneg _)
    let kernel := s.warmTransportOrderedSiteLabelKernel (base := base) (depth := depth) t mark hRoot hFrozen
      v r reg clearance cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish
    let P := s.warmTransportOrderedSitePMF (base := base) (depth := depth) t mark hRoot hFrozen
      v r reg clearance cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish hα a
    (∀ j, j = start ∨ j = finish → δ / 2 ≤ deletionLabelWeight (weight α (cell j) (region j)) a) →
    (∀ j, (P j).toMeasure = kernel j a) ∧
    ∀ (path : Finset J),
      (∀ j ∈ path, j ≠ start → j ≠ finish → quota * α * r ^ 3 / 2 ≤ ((eligible j).card : ℝ)) →
      ∀ (hinge : Bool) (i : Label),
        let terminalSite := if hinge then finish else start
        0 < kernel terminalSite a {i} →
        let d := deletionConditionedSitePMF P terminalSite i
        d terminalSite = PMF.pure i ∧
        (∀ j ∈ path, ∀ l ∈ (d j).support, house l = j) ∧
        ∀ j ∈ path.erase terminalSite, ∀ l, (d j).toMeasure.real {l} ≤ atom / nominal := by
  intro α cell house eligible c atom hα kernel P hEnd
  have hr₀ : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hc : 0 < c := by dsimp [c]; positivity
  have hScale : c * r ≤ α * r ^ 3 := deletionMarkingScale_wholePeriod hη hβMin hβ ht₀ hr₀ hTime
  have hα₀ : 0 < α := div_pos hη (by unfold halfPieces; positivity)
  have hAtom₀ : 0 ≤ atom := by dsimp [atom]; positivity
  have hKernel (j : J) : (P j).toMeasure = kernel j a :=
    s.warmTransportOrderedSitePMF_toMeasure t mark hRoot hFrozen v r reg clearance cap visitors fill
      α cell region (measurableSet_torusMeshCell b.side) start finish hα a j
  have hTerminal (j : J) (hj : j = start ∨ j = finish) :
      (γ * c) * r ≤ α * (volume : Measure X).real (region j) := by
    calc
      _ = γ * (c * r) := by ring
      _ ≤ γ * (α * r ^ 3) := mul_le_mul_of_nonneg_left hScale hγ.le
      _ = α * (γ * r ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hVolume j hj) hα₀.le
  have hEndPos (j : J) (hj : j = start ∨ j = finish) :
      0 < deletionLabelWeight (weight α (cell j) (region j)) a := (half_pos hδ).trans_le (hEnd j hj)
  have hPosHome (path : Finset J)
      (hInside : ∀ j ∈ path, j ≠ start → j ≠ finish → quota * α * r ^ 3 / 2 ≤ ((eligible j).card : ℝ))
      (j : J) (hj : j ∈ path) (l : Label) (hl : 0 < kernel j a {l}) : house l = j := by
    have hLabel := s.mem_warmTransportOrderedHomeLabels_of_siteLabel_pos t mark hRoot hFrozen v r reg clearance
      cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish a j (hEndPos j)
      (fun h₀ h₁ ↦ Finset.card_pos.mp (Nat.cast_pos.mp
        ((show 0 < quota * α * r ^ 3 / 2 by positivity).trans_le (hInside j hj h₀ h₁)))) l hl
    exact (torusRouteHome_eq_iff b.side hm (anchor a l) j).mpr (Finset.mem_filter.mp hLabel).2
  refine ⟨hKernel, ?_⟩
  intro path hInside hinge i terminalSite hi draw'
  have hHinge : terminalSite = start ∨ terminalSite = finish := by cases hinge <;> simp [terminalSite]
  have hHingeHome : house i = terminalSite := by
    have hLabel := s.mem_warmTransportOrderedHomeLabels_of_siteLabel_pos t mark hRoot hFrozen v r reg clearance
      cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish a terminalSite (hEndPos terminalSite)
      (fun h₀ h₁ ↦ (not_or.mpr ⟨h₀,h₁⟩ hHinge).elim) i hi
    exact (torusRouteHome_eq_iff b.side hm (anchor a i) terminalSite).mpr (Finset.mem_filter.mp hLabel).2
  refine ⟨by simp [draw', deletionConditionedSitePMF], ?_, ?_⟩
  · intro j hj l hl
    by_cases h : j = terminalSite
    · have he : l = i := by simpa [draw', deletionConditionedSitePMF, h] using hl
      exact he ▸ hHingeHome.trans h.symm
    · have hD : l ∈ (P j).support := by simpa [draw', deletionConditionedSitePMF, h] using hl
      exact hPosHome path hInside j hj l ((s.warmTransportOrderedSitePMF_support t mark hRoot hFrozen v r reg clearance
        cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish hα a j l).mp hD)
  · intro j hj l
    obtain ⟨h, hPath⟩ := Finset.mem_erase.mp hj
    rw [show draw' j = P j by simp [draw', deletionConditionedSitePMF, h], hKernel]
    have hInv : atom / r ≤ atom / nominal := div_le_div_of_nonneg_left hAtom₀ hNominal hr
    apply le_trans _ hInv
    by_cases hTerm : j = start ∨ j = finish
    · change (s.warmTransportOrderedSiteLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
        α cell region (measurableSet_torusMeshCell b.side) start finish j a).real {l} ≤ atom / r
      rw [warmTransportOrderedSiteLabelKernel, ite_eq_left hTerm,
        s.warmTransportOrderedTerminalLabelKernel_real_singleton t mark hRoot hFrozen v r reg clearance cap visitors fill
          hα (cell j) (region j) (measurableSet_torusMeshCell b.side j)
          (((show 0 < γ * c * r by positivity).trans_le (hTerminal j hTerm)).ne') a (hEndPos j hTerm) l]
      have hL := hEnd j hTerm
      rw [s.deletionLabelWeight_warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance
        cap visitors fill] at hL
      exact (deletionEndpointLabelProbability_le_of_unitMass _ _ _ (mul_pos hγ hc) hr₀ hδ (hTerminal j hTerm)
        (fun i _ ↦ hInt i) (fun i _ ↦ Eventually.of_forall fun z ↦
          s.warmTransportOrderedNormalizedUnary_nonneg t mark hRoot hFrozen v r reg clearance cap visitors fill i (a, z))
        (fun i _ ↦ hUnit i) hL l).trans (div_le_div_of_nonneg_right (le_max_right _ _) hr₀.le)
    · obtain ⟨h₀, h₁⟩ := not_or.mp hTerm
      have hc' := hInside j hPath h₀ h₁
      have hNonempty := Finset.card_pos.mp (Nat.cast_pos.mp
        ((show 0 < quota * α * r ^ 3 / 2 by positivity).trans_le hc'))
      rw [measureReal_def, s.warmTransportOrderedSiteLabelKernel_interior t mark hRoot hFrozen v r reg clearance
        cap visitors fill α cell region (measurableSet_torusMeshCell b.side) start finish j h₀ h₁ a hNonempty l]
      by_cases hl : l ∈ eligible j
      · simp only [eligible, hl, ite_true, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        exact (deletionInteriorLabelProbability_le (eligible j) hQuota hr₀ hc hScale hc').trans
          (div_le_div_of_nonneg_right (le_max_left _ _) hr₀.le)
      · simp only [eligible, hl, ite_false, ENNReal.toReal_zero]
        exact div_nonneg hAtom₀ hr₀.le

end
end BoseEinstein.OpenArmWholePeriodStitch
