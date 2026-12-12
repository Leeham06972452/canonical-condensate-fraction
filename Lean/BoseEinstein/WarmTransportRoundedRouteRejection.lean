import BoseEinstein.WarmRoundedMarkRouteColor
import BoseEinstein.WarmTransportCertifiedCloseTail
import BoseEinstein.WarmTransportJointUpperSiteTests
import BoseEinstein.WarmTransportRetainedPhysicalKernel
import BoseEinstein.WarmTransportRoundedObservedDensity
import BoseEinstein.WarmTransportRoundedRouteSelectionQuota

/-! The five rounded canonical tests bound rejection of the physical route. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature)

local notation "Witness" => GoodSiteWitness.Position

set_option maxHeartbeats 2000000 in
/-- The joint mesh estimates for visitors, regularity, both phases, and
the mark shortage give all five certified tests in witness coordinates. -/
theorem measure_warmTransportCanonicalSiteFailureColor_le_of_roundedTests
    {m n L : ℕ} (hm : 0 < m) (hMesh : m = n * L) {R ζ K unmarked t₀ η : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 8)) {p : ℝ≥0∞}
    (V : Finset Witness) (hV : BalancedPeriodicSites n L R ζ V) (Q : ℕ) :
    let valid (x : Witness) (hx : x ∈ V) (i : Fin 3) : x i < m := hMesh ▸ hV.2.1 x hx i
    let S := subperiodWitnessSites V valid
    let r := torusMeshWidth b.side m
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let k := ⌊t₀ * r ^ 2 / T.val⁻¹⌋₊
    let α := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ k
    let quota := warmRoundedMarkQuota unmarked α r
    let site := warmTransportWitnessSite hm
    let center (x : Witness) := torusMeshCenter b.side (site x)
    let region (x : Witness) := torusTerminalCube b.side (site x) (1 / 4) (fun _ ↦ (0 : Fin 1))
    warmTransportMeshPhaseTail b v T S clearance p →
    canonicalMarkedLoopMeasure b v T α
      {z | ∀ i ∈ S, WarmTransportHalfVisitorFail b T r cap (torusMeshCenter b.side i) z.1} ≤ p ^ S.card →
    canonicalMarkedLoopMeasure b v T α
      {z | ∀ i ∈ S, WarmTransportHalfRegularFail b T r u (torusMeshCenter b.side i) z.1} ≤ p ^ S.card →
    WarmRoundedCanonicalMarkShortage unmarked t₀ η hη p b v T K S →
    halfPieces k ≤ Q → (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
    ∀ c, canonicalMarkedLoopMeasure b v T α {z | ∀ x ∈ V, z ∈
      warmTransportCanonicalSiteFailureColor b T k r u clearance cap Q quota (r / 8) center region c x} ≤
      p ^ V.card := by
  intro valid S r u clearance cap k α quota site center region hPhase hVisitor hRegular hShort hQ hClock c
  have hCenter (x : Witness) (hx : x ∈ V) : center x =
      torusMeshCenter b.side (fun i ↦ ⟨x i, valid x hx i⟩) := by
    apply congrArg (torusMeshCenter b.side)
    exact funext fun i ↦ Fin.ext (Nat.mod_eq_of_lt (valid x hx i))
  rcases c with i | phase
  · fin_cases i
    · exact measure_warmTransportWitnessVisitorFail_le_of_mesh b v T α V valid r cap center hCenter
        (by simpa only [S, card_subperiodWitnessSites] using hVisitor)
    · exact measure_warmTransportWitnessRegularFail_le_of_mesh b v T α V valid r u center hCenter hRegular
    · exact hShort.measure_witnessColor hm V valid u clearance cap Q hQ hClock
  · exact measure_warmTransportCanonicalSiteFailureColor_phase_le b v T α hMesh V hV k cap Q quota
      u clearance (r / 8) center region hCenter p hPhase phase

set_option maxHeartbeats 3200000 in
/-- The original physical sampler's discarded mass on one rounded mesh.
The only site probabilities used are the joint upper tests, the exact
rounded shortage and the quota loss of the selected physical law. -/
theorem integral_one_sub_warmTransportRetainedPhysicalKernel_le_of_roundedTests
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (H J : ℕ) (hDepth : 0 < H + J) {m : ℕ} (hMesh : m = base ^ (H + J))
    {R ζ K unmarked t₀ η : ℝ}
    (hR : R ≤ (base : ℝ) ^ J) (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 8)) (Q : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hp₅ : goodSiteJointFailureBase 5 p ≤ 1) {ε q : ℝ}
    (hZ : 0 < interactionPartitionFunction b v T)
    (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2) (x y : ℕ → Child base) :
    let r := torusMeshWidth b.side m
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let k := ⌊t₀ * r ^ 2 / T.val⁻¹⌋₊
    let α := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ k
    let quota := warmRoundedMarkQuota unmarked α r
    let ν := warmTransportClosedEnvironmentMeasure b T k v r u clearance cap cap α q
    let sampler := warmTransportRetainedPhysicalKernel b T k r quota (depth := H + J)
      (by omega : 4 ≤ base) x y
    let p' := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 2 (goodSiteJointFailureBase 5 p)
    clearance ≤ r → (∀ j, goodSiteOscillationCutoff u j < b.side.val / 2) → confinementRange v ≤ r →
    ε ≤ q ^ (4 * (cap + 1)) → 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3 →
    (∀ z : Torus b.side, WholePeriodCanonicalSupportedMean b T k v r u clearance cap cap ε z z) →
    ENNReal.ofReal (6 * (quota : ℝ) * q) ≤ goodSiteJointFailureBase 5 p →
    halfPieces k ≤ Q → (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
    (∀ V : Finset Witness, ∀ hV : BalancedPeriodicSites (base ^ H) (base ^ J) R ζ V,
      let valid (w : Witness) (hw : w ∈ V) (i : Fin 3) : w i < m :=
        by simpa only [hMesh, pow_add] using hV.2.1 w hw i
      let S := subperiodWitnessSites V valid
      warmTransportMeshPhaseTail b v T S clearance p ∧
      canonicalMarkedLoopMeasure b v T α
        {z | ∀ i ∈ S, WarmTransportHalfVisitorFail b T r cap (torusMeshCenter b.side i) z.1} ≤ p ^ S.card ∧
      canonicalMarkedLoopMeasure b v T α
        {z | ∀ i ∈ S, WarmTransportHalfRegularFail b T r u (torusMeshCenter b.side i) z.1} ≤ p ^ S.card ∧
      WarmRoundedCanonicalMarkShortage unmarked t₀ η hη p b v T K S) →
    p' < 1 → (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
    (∫ z, 1 - warmTransportRouteAcceptance sampler (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂ν) ≤
      rejectionBound base p'.toReal := by
  subst m
  intro r u clearance cap k α quota ν sampler p' hClear hReg hRange hScale hSmall hMean hQuota hQ hClock
    hTests hp' hSmall'
  have hm : 0 < base ^ (H + J) := pow_pos (by omega : 0 < base) _
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hRadius : r ≤ b.side.val := div_le_self b.side.property.le (by exact_mod_cast Nat.succ_le_iff.mpr hm)
  have hDia : r / 8 < b.side.val / 2 := by linarith only [hRadius, hr]
  have hColor (V : Finset Witness) (hV : BalancedPeriodicSites (base ^ H) (base ^ J) R ζ V) := by
    obtain ⟨hPhase, hVisitor, hRegular, hShort⟩ := hTests V hV
    exact measure_warmTransportCanonicalSiteFailureColor_le_of_roundedTests b v T hm (pow_add base H J)
      hη V hV Q hPhase hVisitor hRegular hShort hQ hClock
  rw [integral_one_sub_warmTransportRetainedPhysicalKernel_acceptance]
  exact (warmTransportPhysicalRouteBudget_of_canonicalTests b T k v r u clearance cap α hb hContract H J hDepth
    rfl (div_nonneg hr.le (by norm_num)) hDia (by linarith only [hr]) hClear hReg hZ hRange hr.le hε hq hq₁
    hScale hSmall hMean Q quota p hp hp₅ hQuota hR hζ hζb x y
    (e := 0) (δ := 0) le_rfl le_rfl zero_le_one (fun _ ↦ 0) (fun _ ↦ 0)
    measurable_const measurable_const hColor hp' hSmall').1

end
end BoseEinstein
