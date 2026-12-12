import BoseEinstein.WarmTransportCrossedOrbitGeometry
import BoseEinstein.WarmTransportCrossedUniformNames

/-! Counting original assignments over a single measured physical crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "I" => Fin b.particles
local notation "D" => p.recorded
local notation "τ" => Sigma.fst p
local notation "σ" => Sigma.fst (Sigma.snd p)
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "sel" => @OpenArmWholePeriodStitch.FreeRootTag.selection b k (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "K" => canonicalFreeAssignmentPairNames D τ σ
local notation "Free" => CanonicalFreeMarks D
local notation "In" => CanonicalAvailableAnchors D τ
local notation "Out" => CanonicalAvailableAnchors D σ
local notation "rec[" a "," c "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord (p.crossedStitch a c) F

set_option maxHeartbeats 1300000 in
/-- The actual positive raw terminal branch law is transported exactly
within the fixed physical crossing. -/
theorem map_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbit
    (a a' : p.Left) (c c' : p.Right) (hPair : ((K) (a, c)).1 = ((K) (a', c')).1)
    (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (q : ℝ) :
    let h := p.crossedStitch_closure_eq_of_pairing a a' c c' hPair
    (wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q).map
      (p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F) =
      wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a' c' q := by
  intro h
  rw [wholePeriodCanonicalTerminalSelectedRecord_eq_closed, wholePeriodCanonicalTerminalSelectedRecord_eq_closed]
  exact p.map_warmTransportPhysicalClosedRecordLaw_crossedOrbit a a' c c' r reg clearance cap visitors F
    (p.stitch.canonicalFreezeFill p.tag.root) h v q sel

/-- A fixed crossing with the representative original naming. -/
def warmTransportCrossedOrbitRepresentative (cross : In ≃ Out) : p.Left × p.Right :=
  (K).symm (cross, canonicalRepresentativeFreeAnchors D τ)

/-- The actual assignment of both halves at one fixed crossing and original naming. -/
def warmTransportCrossedOrbitNamed (cross : In ≃ Out) (names : Free ≃ In) : p.Left × p.Right :=
  (K).symm (cross, names)

local notation "base[" cross "]" => p.warmTransportCrossedOrbitRepresentative cross
local notation "named[" cross "," names "]" => p.warmTransportCrossedOrbitNamed cross names

private theorem warmTransportCrossedOrbit_pairing (cross : In ≃ Out) (names : Free ≃ In) :
    ((K) (base[cross])).1 = ((K) (named[cross,names])).1 := by
  have hBase := congrArg Prod.fst ((K).apply_symm_apply (cross, canonicalRepresentativeFreeAnchors D τ))
  have hNamed := congrArg Prod.fst ((K).apply_symm_apply (cross, names))
  exact hBase.trans hNamed.symm

/-- Read a physical record at the original naming selected inside its fixed crossing. -/
def warmTransportCrossedOrbitRead (cross : In ≃ Out) (names : Free ≃ In) :
    rec[(base[cross]).1,(base[cross]).2] ≃ᵐ rec[(named[cross,names]).1,(named[cross,names]).2] :=
  p.warmTransportCrossedOrbitFreezeEquiv (base[cross]).1 (named[cross,names]).1
    (base[cross]).2 (named[cross,names]).2
    (p.crossedStitch_closure_eq_of_pairing _ _ _ _ (p.warmTransportCrossedOrbit_pairing cross names)) F

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" a "," c "," q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q

set_option maxHeartbeats 1600000 in
/-- The measured canonical crossing sum separates into one physical
closed law per crossing and the finite count of actual original namings. -/
theorem lintegral_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbits (q : ℝ)
    (test : ∀ (a : p.Left) (c : p.Right), rec[a,c] → ℝ≥0∞)
    (hTest : ∀ a c, Measurable (test a c)) :
    (∑ a : p.Left, ∑ c : p.Right, ∫⁻ z, test a c z ∂P[a,c,q]) =
    ∑ cross : In ≃ Out, ∫⁻ z, (∑ names : Free ≃ In,
      test (named[cross,names]).1 (named[cross,names]).2
        (p.warmTransportCrossedOrbitRead cross names z))
      ∂P[(base[cross]).1,(base[cross]).2,q] := by
  let H := fun (a : p.Left) (c : p.Right) ↦ ∫⁻ z, test a c z ∂P[a,c,q]
  have hSum := sum_canonicalFreeAssignmentPairNames D τ σ (fun cross names ↦
    H (named[cross,names]).1 (named[cross,names]).2)
  have hInner (a : p.Left) (c : p.Right) :
      H a c = H (named[((K) (a, c)).1,((K) (a, c)).2]).1 (named[((K) (a, c)).1,((K) (a, c)).2]).2 := by
    have he : named[((K) (a, c)).1,((K) (a, c)).2] = (a, c) := (K).symm_apply_apply (a, c)
    rw [he]
  change (∑ a : p.Left, ∑ c : p.Right, H a c) = _
  rw [Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun c _ ↦ hInner a c)), hSum]
  apply Finset.sum_congr rfl
  intro cross _
  erw [lintegral_finsetSum _ (fun names _ ↦ (hTest _ _).comp (p.warmTransportCrossedOrbitRead cross names).measurable)]
  apply Finset.sum_congr rfl
  intro names _
  let φ := p.warmTransportCrossedOrbitRead cross names
  have hMap : (P[(base[cross]).1,(base[cross]).2,q]).map φ = P[(named[cross,names]).1,(named[cross,names]).2,q] :=
    p.map_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbit _ _ _ _
      (p.warmTransportCrossedOrbit_pairing cross names) v r reg clearance cap visitors q
  change (∫⁻ z, test (named[cross,names]).1 (named[cross,names]).2 z ∂P[(named[cross,names]).1,(named[cross,names]).2,q]) = _
  erw [← hMap, lintegral_map (hTest _ _) φ.measurable]
  rfl

end
end BoseEinstein.WholePeriodCanonicalRawBranch
