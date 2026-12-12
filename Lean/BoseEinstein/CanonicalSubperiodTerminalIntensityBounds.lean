import BoseEinstein.CanonicalSubperiodTrimmedPhysicalIntensity
import BoseEinstein.CanonicalSubperiodTerminalNativeHitBounds
import BoseEinstein.CanonicalSubperiodPathHomeCount

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Label" => Fin b.particles
local notation "Cells[" m "]" => CanonicalSubperiodTerminalCellIndex b m

omit l hr regularity clearance anchorCap visitorCap baseline fill in
/-- Closed canonical population deviation from the target terminal intensity. -/
def canonicalSubperiodTerminalCountDeviation (Q : Set Pos) (target : ℝ) : ℝ :=
  ∫ p, |canonicalTerminalCount b Q (fun _ ↦ univ) p / (volume : Measure Pos).real Q - target|
    ∂canonicalLoopMeasure b v T

omit regularity clearance anchorCap visitorCap baseline fill in
/-- Expected physical diameter loss, normalized by the terminal cube volume. -/
def canonicalSubperiodTerminalTrimmedDiameterCost (R w : ℝ) (Q : Set Pos) : ℝ :=
  canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
    (canonicalSubperiodTerminalDiameterLossAt b r (subperiodTerminalTrimDiameter R w) Q p : ℝ) /
      (volume : Measure Pos).real Q)

omit baseline fill in
/-- The population, diameter, failed-site and recording costs plus the
local exclusion error for one terminal cube. -/
def canonicalSubperiodTerminalPhysicalIntensityError {m : ℕ} (site : Child m) (w : ℝ) (Q : Set Pos)
    (target q loss : ℝ) : ℝ :=
  let R := torusMeshWidth b.side m
  let V := (volume : Measure Pos).real Q
  let D := canonicalSubperiodFreezeData b r R regularity clearance anchorCap visitorCap
  let badSite := {p | ¬D.SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site)}
  let deviation := canonicalSubperiodTerminalCountDeviation b v T Q target
  2 * deviation + canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w Q +
    target * (canonicalSubperiodLiftedMeasure b v T l hr).real badSite + (6 * q) * (target + deviation) +
    (loss / V) * ((b.particles : ℝ) / b.side.val ^ 3 * (4 * Real.pi * (6 * R + R) ^ 3))

set_option maxHeartbeats 1500000 in
/-- The physical endpoint intensity has the actual closed path errors and
an explicit one-home exclusion cost. -/
theorem integral_abs_canonicalSubperiodTerminalIntensity_sub_le_of_nativeArmDensityBounds
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hSide : r ≤ b.side.val ^ 2)
    {m : ℕ} (hm : 0 < m) (site : Child m)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ torusMeshWidth b.side m)
    (hRange : confinementRange v ≤ torusMeshWidth b.side m)
    {w : ℝ} (hw : 0 < w) {Q : Set Pos} (hQ : MeasurableSet Q) (hCore : Q ⊆ torusTrimmedMeshCell b.side site w)
    (hVol : 0 < (volume : Measure Pos).real Q) (target : ℝ)
    {ε q lower upper : ℝ} (hε : 0 < ε) (hq : 0 < q) (hqHalf : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hLower : 0 < lower) (hUpper : 0 < upper) :
    let R := torusMeshWidth b.side m
    let V := (volume : Measure Pos).real Q
    let ν := canonicalSubperiodTerminalCellEnvironment b v l hr R regularity clearance anchorCap visitorCap
      baseline fill T q hm
    let vol := 4 * Real.pi * clearance ^ 3
    let M₀ := max (deletionRetainedUnaryDensityConstant lower upper) 2 / R ^ 3
    let massFloor := 1 - M₀ * (((visitorCap + anchorCap : ℕ) : ℝ) * vol)
    let loss := M₀ / massFloor * (((2 * anchorCap : ℕ) : ℝ) * vol)
    (∀ (τ σ : Equiv.Perm Label) (F : Finset Label) (i : Label) (hi : i ∉ F) (x : Pos),
      SubperiodSplitDeficitBoundAE b i v l hr τ σ F hi R regularity clearance
        anchorCap visitorCap baseline fill ε x x) →
    (∀ k : Cells[m], CanonicalSubperiodTerminalNativeArmDensityBounds b k.1 v l hr R regularity clearance
      anchorCap visitorCap baseline fill q lower upper hm k.2) →
    ((visitorCap + anchorCap : ℕ) : ℝ) * vol ≤ R ^ 3 / 2 → 0 < massFloor → loss < 1 →
    (∫ e, |canonicalSubperiodTerminalIntensity v hr R regularity clearance anchorCap visitorCap baseline fill
      hm site V Q e - target| ∂ν) ≤ canonicalSubperiodTerminalPhysicalIntensityError b v T l hr regularity clearance
      anchorCap visitorCap site w Q target q loss := by
  intro R V ν vol M₀ massFloor loss hSplit hArm hCell hFloor hLoss
  have hR : 0 < R := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM₀ : 0 ≤ M₀ := div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)) (pow_nonneg hR.le _)
  have hLoss₀ : 0 ≤ loss := by
    dsimp only [loss, vol]
    exact mul_nonneg (div_nonneg hM₀ hFloor.le) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have hHome := sum_integral_canonicalSubperiodTerminalHomeCount_le_of_splitDeficits b v T l hr R regularity
    clearance anchorCap visitorCap baseline fill hl ht hZ hR.le hRange hε hq hqHalf hScale hqSmall hSplit hm site
  have hCalibrate := integral_abs_canonicalSubperiodTerminalIntensity_sub_le_of_trimmedPhysicalLosses b v T l hr regularity
    clearance anchorCap visitorCap baseline fill hl ht hZ hSide hm site hsr hRange hw hQ hCore hVol target
    (ε := loss) hε hq hqHalf hScale hqSmall hSplit
  have h := hCalibrate (fun k ↦ by
    have hReplace := canonicalSubperiodPairCellHitProbability_sub_unary_le_of_nativeArmDensityBounds_ae b k.1 v l hr R
      regularity clearance anchorCap visitorCap baseline fill hl hSide q hm rfl k.2 hQ hs hsr hCell
      hLower hUpper (hArm k) hFloor hLoss
    exact Measure.ae_smul_measure (hReplace.mono fun _ hp a _ ↦ hp a) (canonicalSubperiodPairFibreWeight b v T k.1))
  unfold canonicalSubperiodTerminalPhysicalIntensityError canonicalSubperiodTerminalCountDeviation
    canonicalSubperiodTerminalTrimmedDiameterCost
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hHome (div_nonneg hLoss₀ hVol.le)))

end
end BoseEinstein
