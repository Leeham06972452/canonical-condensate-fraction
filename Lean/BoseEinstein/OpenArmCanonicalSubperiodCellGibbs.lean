import BoseEinstein.OpenArmCanonicalSubperiodCutoffPositiveLaw

/-! # Retained physical endpoint laws on recorded mark cells -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal MeasureTheory

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "m" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "unary" => canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The physical selected joint law before recording cells or separating
the outside positions from retained ones. -/
def canonicalSubperiodClosedSelectionSummand (q : ℝ) (s : RemainingArm F → Bool) :
    Measure (Obs × (I → Pos)) :=
  ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume).withDensity
    (fun p ↦ base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2))

/-- In one specified cell record the only new contribution to each
physical paired unary is that label's cell indicator. -/
def canonicalSubperiodCellUnary (cells : I → Set Pos) (e : Obs) (i : I) : Pos → ℝ :=
  (cells i).indicator (unary e i)

private theorem deletionPositionGibbsWeight_cellUnary
    {J X : Type*} [Fintype J] [DecidableEq J] (E : Finset (J × J))
    (cells : J → Set X) (f : J → X → ℝ) (w : X → X → ℝ) (u : J → X) :
    deletionPositionGibbsWeight E (fun i ↦ (cells i).indicator (f i)) w u =
      (univ.pi cells).indicator (deletionPositionGibbsWeight E f w) u := by
  classical
  by_cases hu : u ∈ univ.pi cells
  · rw [indicator_of_mem hu]
    unfold deletionPositionGibbsWeight
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ indicator_of_mem (hu i (mem_univ i)) _
  · rw [indicator_of_notMem hu]
    have hBad : ∃ i, u i ∉ cells i := by simpa only [mem_pi, mem_univ, forall_true_left, not_forall] using hu
    obtain ⟨i, hi⟩ := hBad
    unfold deletionPositionGibbsWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), zero_mul]

set_option maxHeartbeats 1600000 in
/-- Conditional on the actual frozen record and outside positions, the
retained free marks on a specified measurable cell slice have the
normalized hard-core Gibbs law with the physical masked paired unaries. -/
theorem canonicalSubperiodClosedSelectionSummand_cells_retainedGibbs
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) (s : RemainingArm F → Bool)
    (cells : I → Set Pos) (hCell : ∀ i, MeasurableSet (cells i)) (R : Finset I)
    (hFree : R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false)) :
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
    let C : Set (Obs × (I → Pos)) := {p | ∀ i, p.2 i ∈ cells i}
    let P := (canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s).restrict C
    let f := canonicalSubperiodCellUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells
    let G := fun p : (Obs × ({i // i ∉ R} → Pos)) × (R → Pos) ↦
      deletionRetainedPositionWeight R (fun x y ↦ torusDistance b.side x y ≤ clearance)
        (f p.1.1) (p.1.2, p.2)
    P.map T = (P.map (Prod.fst ∘ T)) ⊗ₘ deletionExteriorConditional volume G := by
  intro T C P f G
  let ν := canonicalSubperiodFrozenMarkPrior b l hr τ σ F
  let μ := (volume : Measure Pos)
  let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
  let H (x y : Pos) : ℝ := if bad x y then 0 else 1
  let c := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill
  let E := Finset.univ.filter fun p : I × I ↦ p.1 ≠ p.2
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure ν := by dsimp [ν, canonicalSubperiodFrozenMarkPrior]; infer_instance
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hSel : Measurable (fun p : Obs × (I → Pos) ↦ (m p.1).selectionWeight q s p.2) :=
    measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s
  have hRecord : Measurable c := measurable_canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill
  have hC : MeasurableSet C := by
    have he : C = (Prod.snd : Obs × (I → Pos) → (I → Pos)) ⁻¹' (univ.pi cells) := by
      ext p
      change (∀ i, p.2 i ∈ cells i) ↔ p.2 ∈ univ.pi cells
      simp only [mem_pi, mem_univ, forall_true_left]
    rw [he]
    exact measurable_snd (MeasurableSet.pi (Set.to_countable _) (fun i _ ↦ hCell i))
  have hMeas (i : I) : Measurable (fun p : Obs × Pos ↦ f p.1 i p.2) := by
    have hU := measurable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill i
    exact hU.indicator (measurable_snd (hCell i))
  have hNonneg (e : Obs) (i : I) (x : Pos) : 0 ≤ f e i x :=
    indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _) _
  have hInt (e : Obs) (i : I) : Integrable (f e i) μ :=
    (integrable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hSide e i).indicator (hCell i)
  have hBad : MeasurableSet {p : Pos × Pos | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hP : P = (ν.prod (Measure.pi fun _ : I ↦ μ)).withDensity (fun p ↦
      (c p.1 * ENNReal.ofReal (deletionPositionGibbsWeight E (f p.1) H p.2)) *
        ENNReal.ofReal ((m p.1).selectionWeight q s p.2)) := by
    unfold P canonicalSubperiodClosedSelectionSummand
    rw [restrict_withDensity hC, ← withDensity_indicator hC]
    congr 1
    funext p
    have g : base p = c p.1 * ENNReal.ofReal (deletionPositionGibbsWeight E (unary p.1) H p.2) :=
      canonicalSubperiodPhysicalEndpointBase_eq_retainedGibbs b v l hr τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill p.1 p.2
    have hF : deletionPositionGibbsWeight E (f p.1) H p.2 =
        (univ.pi cells).indicator (deletionPositionGibbsWeight E (unary p.1) H) p.2 :=
      deletionPositionGibbsWeight_cellUnary E cells (unary p.1) H p.2
    rw [hF]
    by_cases hp : p.2 ∈ univ.pi cells
    · rw [indicator_of_mem (show p ∈ C from fun i ↦ hp i (mem_univ i)), indicator_of_mem hp, g]
    · rw [indicator_of_notMem (fun h : p ∈ C ↦ hp (fun i _ ↦ h i)), indicator_of_notMem hp,
        ENNReal.ofReal_zero, mul_zero, zero_mul]
  rw [hP]
  exact OpenArmEndpointModel.recordedExteriorSummand_map_split_retained m ν μ q s R (fun _ ↦ hFree)
    hSel c hRecord f hMeas hNonneg hInt bad hBad

end
end BoseEinstein
