import BoseEinstein.WarmTransportCommonAcceptedMargin
import BoseEinstein.WarmTransportPhysicalHeldHitVariation

/-! The held terminal law and the rounded threshold-resampled warm mixture. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter GoodSiteRouting MarkedSegment MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000

variable {b : Box} {k n : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "I" => Fin (n + 1)
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "ρ" => Measure.pi (fun _ : I ↦ (volume : Measure X))
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "norm" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "domain" => s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
local notation "likelihood" =>
  s.warmTransportCommonAcceptedLikelihood t all hAll hFrozen v r reg clearance cap visitors fill

/-- On a held warm Gibbs fibre the exact hit-and-delete law is close to
the physical rounded threshold resampling mixture. The error combines
the lost terminal exclusions and the averaged route likelihood error.
Both sides use the same readout after deleting the fixed hinge. -/
theorem warmTransportRoundedHeldMargin_totalVariation_le
    {Y : Type*} [MeasurableSpace Y]
    {base level depth : ℕ} {Good : (i : ℕ) → Child (base ^ i) → Prop}
    {x y : ℕ → Child base} {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)}
    (hb : 4 ≤ base) (hj : level < depth) (hb30 : 30 < base) (hAccept : Accepted depth Good O x y)
    (hChild : ∀ j < depth, ∀ (w : Child (base ^ j)) (u : Child base), Good j w → Safe (O j w) u →
      Good (j + 1) (nextPoint base j (w, u)))
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (a : Held) (second : Bool) (K : (i : I) → Kernel ({l : I // l ≠ i} → X) Y)
    [∀ i, IsMarkovKernel (K i)]
    (hWidth : r = torusMeshWidth b.side (base ^ (level + 1))) (hs₀ : 0 ≤ clearance) (hs : clearance ≤ r)
    {upper lower : ℝ} (hLower : 0 < lower)
    (hPart : 0 < ∫ u, deletionCompleteGibbsWeight bad (raw a) u ∂ρ)
    (hUnary : ∀ i z, norm i (a, z) ≤ upper / r ^ 3)
    {nominal η β βMin t₀ quota δ γ : ℝ} (hNominal : 0 < nominal) (hr : nominal ≤ r)
    (hη : 0 < η) (hβMin : 0 < βMin) (hβ : βMin ≤ β) (ht₀ : 0 < t₀) (hTime : β ≤ t₀ * r ^ 2)
    (hQuota : 0 < quota) (hδ : 0 < δ) (hγ : 0 < γ)
    (region : Child (base ^ (level + 1)) → Set X) :
    let J := Child (base ^ (level + 1))
    let P := GoodRoutePath Good x y (level + 1)
    let start := ancestor x (level + 1)
    let finish := ancestor y (level + 1)
    let first := if second then finish else start
    let cell := torusMeshCell b.side (m := base ^ (level + 1))
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let siteDraw := s.warmTransportOrderedSitePMF t all hAll hFrozen v r reg clearance cap visitors fill
      α cell region (measurableSet_torusMeshCell b.side) start finish
      (div_nonneg hη.le (Nat.cast_nonneg _)) a
    let home := fun i ↦ torusRouteHome b.side (pow_pos (by omega : 0 < base) (level + 1)) (anchor a i)
    let eligible := fun j ↦ s.warmTransportOrderedHomeLabels t all hAll hFrozen (cell j) a
    let sites := fun p : P ↦ p.val.val.support.toFinset
    let low := lower / r ^ 3
    let M := max upper 2 / r ^ 3
    let G := max 1 (2 / lower)
    let B := 4 * Real.pi * clearance ^ 3
    let c := η * βMin / (3 * t₀)
    let q := max (2 / (quota * c)) (2 / (δ * (γ * c))) / nominal
    let κ := 56 * M * B + q * (2 * G - 1)
    MeasurableSet (region first) →
    (∀ j, j = start ∨ j = finish → γ * r ^ 3 ≤ (volume : Measure X).real (region j)) →
    (∀ j, j = start ∨ j = finish → δ / 2 ≤ deletionLabelWeight
      (s.warmTransportOrderedEndpointLabelWeight t all hAll hFrozen v r reg clearance cap visitors fill
        α (cell j) (region j)) a) →
    (∀ p j, j ∈ sites p → j ≠ start → j ≠ finish → quota * α * r ^ 3 / 2 ≤ ((eligible j).card : ℝ)) →
    (∀ i j, (periodicGrid (base ^ (level + 1))).Adj (home i) (home j) →
      r ^ 3 / 2 ≤ (volume : Measure X).real (domain (home i) i j low a)) →
    M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    let π := (ρ).withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity ρ
      (deletionCompleteGibbsWeight bad (raw a)) u))
    let w (i : I) := ∫ z in region first, norm i (a, z)
    let R (i : I) (p : P) (labels : J → I) := likelihood a p labels home second i low
    let draw (i : I) := deletionConditionedSitePMF siteDraw first i
    let Rmix (i : I) (p : P) := deletionSampledLabelLikelihood (fun j ↦ (draw i j).toMeasure) (R i p)
    let likelihoodMix (i : I) :=
      averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild (level + 1)) (Rmix i)
    let Raccept (i : I) :=
      if 0 < (siteDraw first).toMeasure.real {i} then likelihoodMix i else fun _ ↦ 1
    let φ := @deletionRetainedRemainder I X
    let A (i : I) := {u : I → X | u i ∈ region first}
    let Q (i : I) := π.withDensity (fun u ↦ ENNReal.ofReal (Raccept i u))
    ∃ (hπ : IsProbabilityMeasure π) (hQ : ∀ i, IsFiniteMeasure (Q i)),
      let _ : IsProbabilityMeasure π := hπ
      let _ (i : I) : IsFiniteMeasure (Q i) := hQ i
      ((∑ i ∈ eligible first, (K i ∘ₘ ((π.restrict (A i)).map (φ i))).toSignedMeasure) -
        ∑ i ∈ eligible first, w i • (K i ∘ₘ (Q i).map (φ i)).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (((eligible first).card : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B))) +
          ENNReal.ofReal (∑ i ∈ eligible first, w i) * ENNReal.ofReal (Real.sqrt
            (Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
              (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1)) := by
  intro J P start finish first cell α siteDraw home eligible sites low M G B c q κ
    hU hVolume hTerminal hSupply hEdges hBudget hκ π w R draw Rmix likelihoodMix Raccept φ A Q
  have hr₀ := hNominal.trans_le hr
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hUnaryM (i : I) (z : X) : norm i (a, z) ≤ M := (hUnary i z).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hM (i : I) : ∀ᵐ z ∂(volume : Measure X), norm i (a, z) ≤ M := Eventually.of_forall (hUnaryM i)
  obtain ⟨hLaw, hProb, _, _, _, _⟩ :=
    s.warmTransportHeldGibbs_overlapProperties t all hAll hFrozen v r reg clearance cap visitors fill a hr₀.le hM hPart
  have hπ : IsProbabilityMeasure π := by
    dsimp only [π]
    rw [hLaw]
    exact hProb
  have hSmall : M * (((2 * cap : ℕ) : ℝ) * B) < 1 := by
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hMono : M * ((cap : ℝ) * B) ≤ M * (((cap + 1 : ℕ) : ℝ) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ cap) hB) hM₀
    push_cast
    linarith only [hBudget, hMono]
  have hFirst : first = start ∨ first = finish := by cases second <;> simp [first]
  have hα : 0 < α := by dsimp [α]; unfold halfPieces; positivity
  have hDenom : 0 < α * (volume : Measure X).real (region first) :=
    mul_pos hα ((show 0 < γ * r ^ 3 by positivity).trans_le (hVolume first hFirst))
  let ε := ENNReal.ofReal (Real.sqrt
    (Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
      (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1))
  have hFixed (i : I) (hi : 0 < (siteDraw first).toMeasure.real {i}) :=
    s.warmTransportRoundedCommonAccepted_fixedHingeVariation_le t all hAll hFrozen v r reg clearance cap visitors
      fill hb hj hb30 hAccept hChild hContract a second i hWidth hs₀ hs hLower hPart hUnary
      hNominal hr hη hβMin hβ ht₀ hTime hQuota hδ hγ region
      hVolume hTerminal hSupply hi hEdges hBudget hκ
  have hInt (i : I) : Integrable (Raccept i) π := by
    by_cases hi : 0 < (siteDraw first).toMeasure.real {i}
    · rw [show Raccept i = likelihoodMix i from ite_eq_left hi]
      exact (hFixed i hi).2.1
    · rw [show Raccept i = (fun _ ↦ 1) from ite_eq_right hi]
      exact integrable_const _
  have hNonneg (i : I) : 0 ≤ᵐ[π] Raccept i := by
    by_cases hi : 0 < (siteDraw first).toMeasure.real {i}
    · rw [show Raccept i = likelihoodMix i from ite_eq_left hi]
      exact Eventually.of_forall (hFixed i hi).2.2.1
    · rw [show Raccept i = (fun _ ↦ 1) from ite_eq_right hi]
      exact Eventually.of_forall fun _ ↦ zero_le_one
  have hTV (i : I) (hi : i ∈ eligible first) (hwi : 0 < w i) :
      SignedMeasure.totalVariation
        ((π.withDensityᵥ (Raccept i)).map (φ i) - (π.withDensityᵥ (fun _ ↦ (1 : ℝ))).map (φ i)) univ ≤ ε := by
    have hAtom := s.warmTransportOrderedSitePMF_terminal_mul_mass t all hAll hFrozen v r reg clearance cap visitors
      fill a α hα.le cell region (measurableSet_torusMeshCell b.side) start finish first hFirst hDenom
      ((half_pos hδ).trans_le (hTerminal first hFirst)) i
    change (∑ l ∈ eligible first, w l) * (siteDraw first).toMeasure.real {i} =
      (if i ∈ eligible first then w i else 0) at hAtom
    rw [ite_eq_left hi] at hAtom
    have hh : 0 < (siteDraw first).toMeasure.real {i} := by
      apply lt_of_le_of_ne measureReal_nonneg
      intro hz
      rw [← hz, mul_zero] at hAtom
      exact hwi.ne' hAtom.symm
    have hR : Raccept i = likelihoodMix i := ite_eq_left hh
    rw [hR]
    exact (hFixed i hh).2.2.2
  refine ⟨hπ, fun i ↦ isFiniteMeasure_withDensity_ofReal (hInt i).2, ?_⟩
  exact s.warmTransportHeldGibbsHitMixture_likelihoodVariation_le t all hAll hFrozen v r reg clearance cap visitors
    fill a (eligible first) K hU hs₀ hs hM₀ hM hPart hSmall Raccept ε hπ hInt hNonneg hTV

end
end BoseEinstein.OpenArmWholePeriodStitch
