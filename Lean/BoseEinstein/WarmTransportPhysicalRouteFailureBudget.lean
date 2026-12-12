import BoseEinstein.WarmTransportCertifiedJointSiteTests
import BoseEinstein.WarmTransportPhysicalRetainedRouteBudget

/-! Original canonical site tests supply the measured warm route budget. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

private theorem tendsto_warmTransportRouteWitnessBase (base : ℕ) :
    Tendsto (fun p : ℝ≥0∞ ↦ (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 2 (goodSiteJointFailureBase 5 p))
      (𝓝 0) (𝓝 0) := by
  have hMul : ContinuousAt (fun p : ℝ≥0∞ ↦ (base : ℝ≥0∞) ^ 6 * p) 0 :=
    ENNReal.continuousAt_const_mul (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
  simpa only [ContinuousAt, mul_zero, Function.comp_def] using
    hMul.tendsto.comp ((tendsto_goodSiteJointFailureBase (by decide : 0 < 2)).comp
      (tendsto_goodSiteJointFailureBase (by decide : 0 < 5)))

/-- Choose the tolerance for the original canonical tests before the
rounded mesh and the endpoints. Both witness counts and the mixing of
physical failure events are paid within the same tolerance. -/
theorem exists_warmTransportRouteTestTolerance (base : ℕ) {tol : ℝ} (hTol : 0 < tol) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ goodSiteJointFailureBase 5 p ≤ 1 ∧
      let p' := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 2 (goodSiteJointFailureBase 5 p)
      p' < 1 ∧ (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 ∧ rejectionBound base p'.toReal < tol := by
  let p' (p : ℝ≥0∞) := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 2 (goodSiteJointFailureBase 5 p)
  let q' (p : ℝ≥0∞) := (base : ℝ≥0∞) ^ 6 * (p' p) ^ (1 / (61 ^ 3 : ℝ))
  have hBase : (base : ℝ≥0∞) ^ 6 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hp : Tendsto p' (𝓝 0) (𝓝 0) := tendsto_warmTransportRouteWitnessBase base
  have hq : Tendsto q' (𝓝 0) (𝓝 0) := by
    have hExp : 0 < (1 / (61 ^ 3 : ℝ)) := by norm_num
    have hRpow : ContinuousAt (fun s : ℝ≥0∞ ↦ s ^ (1 / (61 ^ 3 : ℝ))) 0 :=
      ENNReal.continuous_rpow_const.continuousAt
    have hPow : ContinuousAt (fun s : ℝ≥0∞ ↦ (base : ℝ≥0∞) ^ 6 * s ^ (1 / (61 ^ 3 : ℝ))) 0 :=
      (ENNReal.continuousAt_const_mul (Or.inl hBase)).comp hRpow
    simpa only [q', Function.comp_def, ENNReal.zero_rpow_of_pos hExp, mul_zero] using hPow.tendsto.comp hp
  have hRej : Tendsto (fun p ↦ rejectionBound base (p' p).toReal) (𝓝 0) (𝓝 0) := by
    have hReal := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto
    exact (tendsto_rejectionBound base).comp (hReal.comp hp)
  have hId : Tendsto (fun p : ℝ≥0∞ ↦ p) (𝓝 0) (𝓝 0) := tendsto_id
  have hOne : (0 : ℝ≥0∞) < 1 := zero_lt_one
  have hT5 := tendsto_goodSiteJointFailureBase (by decide : 0 < 5)
  have hAll := ((tendsto_order.1 hId).2 1 hOne).and (((tendsto_order.1 hT5).2 1 hOne).and
    (((tendsto_order.1 hp).2 1 hOne).and (((tendsto_order.1 hq).2 1 hOne).and
      ((tendsto_order.1 hRej).2 tol hTol))))
  have hPos : ∀ᶠ p : ℝ≥0∞ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  obtain ⟨p, hp₀, h1, h5, hp', hq', hRej'⟩ := (hPos.and (hAll.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨p, hp₀, h1.le, h5.le, hp', hq', hRej'⟩

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap : ℕ) (α : Icc (0 : ℝ) 1)

local notation "Ω" => WarmTransportClosedEnvironment b T k
local notation "X" => Torus b.side
local notation "Witness" => GoodSiteWitness.Position
local notation "μ" => warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap cap
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap cap
local notation "candidate" => fun site ↦ warmTransportEnvironmentCandidateHomeCount b T k r (torusMeshCell b.side site)
local notation "observed" => fun site ↦ warmTransportEnvironmentObservedTerminalCount b T k r (torusMeshCell b.side site) univ

/-- Read the witness's natural coordinates on the periodic fine mesh. -/
def warmTransportWitnessSite {m : ℕ} (hm : 0 < m) (w : Witness) : Child m :=
  fun i ↦ ⟨w i % m, Nat.mod_lt _ hm⟩

set_option maxHeartbeats 2300000 in
/-- Joint canonical tests at the rounded sites yield geometric rejection
and the intensity-weighted rejection and radius-30 encounter estimates
for the actual selected warm environment. -/
theorem warmTransportPhysicalRouteBudget_of_canonicalTests {base : ℕ} (hb : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1) (H J : ℕ) (hDepth : 0 < H + J)
    (hRadius : r = torusMeshWidth b.side (base ^ (H + J))) {diameter : ℝ}
    (hDia : 0 ≤ diameter) (hDiaSide : diameter < b.side.val / 2) (hDiaSite : diameter < r / 4)
    (hClear : clearance ≤ r) (hReg : ∀ j, goodSiteOscillationCutoff reg j < b.side.val / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ r) (hr : 0 ≤ r)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x : X, supported ε x x) (Q quota : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1)
    (hp₅ : goodSiteJointFailureBase 5 p ≤ 1)
    (hqLoss : ENNReal.ofReal (6 * (quota : ℝ) * q) ≤ goodSiteJointFailureBase 5 p)
    {R ζ : ℝ} (hR : R ≤ (base : ℝ) ^ J) (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (x y : ℕ → Child base) {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (he : e ≤ 1)
    (a c : Ω → ℝ) (ha : Measurable a) (hc : Measurable c) :
    let m := base ^ (H + J)
    let hm : 0 < m := pow_pos (by omega : 0 < base) _
    let site := warmTransportWitnessSite hm
    let center (w : Witness) := torusMeshCenter b.side (site w)
    let region (w : Witness) := torusTerminalCube b.side (site w) (1 / 4) (fun _ ↦ (0 : Fin 1))
    let ν := μ α q
    let p' := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 2 (goodSiteJointFailureBase 5 p)
    let leaf (z : Ω) (l : ℕ) (v : Child (base ^ l)) :=
      warmTransportFineHomeShortage b T k (observed : Child m → Ω → ℝ≥0∞) quota z (fun i ↦ (v i).val)
    let Good (z : Ω) := recursivelyGood (H + J) (leaf z)
    let A := {z | Accepted (H + J) (Good z) (routeObstacle (Good z)) x y}
    let w (z : Ω) := commonDeletionWeight e δ (a z) (c z)
    (∀ S : Finset Witness, BalancedPeriodicSites (base ^ H) (base ^ J) R ζ S → ∀ c,
      canonicalMarkedLoopMeasure b v T α {z | ∀ w ∈ S, z ∈
        warmTransportCanonicalSiteFailureColor b T k r reg clearance cap Q quota diameter center region c w} ≤
          p ^ S.card) →
    p' < 1 → (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
      ν.real Aᶜ ≤ rejectionBound base p'.toReal ∧
      (∫ z in Aᶜ, w z ∂ν) ≤ e * rejectionBound base p'.toReal ∧
      (∫ z, w z * routePatternMoment (by omega : 4 ≤ base) x y (routeLeafPattern (leaf z) (H + J))
        30 (routeEncounterExponent base) ∂ν) ≤ routeEncounterMomentBound base := by
  intro m hm site center region ν p' leaf Good A w hTests hp' hq'
  apply warmTransportPhysicalRetainedRouteBudget_of_candidates b T k v r reg clearance cap cap hb hContract H J
    hDepth hZ hRange hr α.property.1 α.property.2 hε hq hq₁ hScale hSmall hMean quota _ hp₅ hqLoss hR hζ hζb
    (x := x) (y := y) (hδ₀ := hδ₀) (hδ := hδ) (he := he) (a := a) (c := c) (ha := ha) (hc := hc) ?_ hp' hq'
  intro S hS
  have hValid (u : S) : ∀ i, u.val i < m := by
    rw [show m = base ^ H * base ^ J from pow_add base H J]
    exact hS.2.1 u.val u.property
  have hSite (u : S) : site u.val = fun i ↦ ⟨u.val i, hValid u i⟩ :=
    funext fun i ↦ Fin.ext (Nat.mod_eq_of_lt (hValid u i))
  have hBefore : {z | ∀ w ∈ S, warmTransportFineHomeShortage b T k
      (candidate : Child m → Ω → ℝ≥0∞) quota z w} =
      {z | ∀ u : S, candidate (site u.val) z < (quota : ℝ≥0∞)} := by
    ext z
    simp only [mem_ofPred_eq, Subtype.forall]
    constructor
    · intro h u hu
      rw [hSite ⟨u, hu⟩]
      exact (h u hu).choose_spec
    · intro h u hu
      refine ⟨hValid ⟨u, hu⟩, ?_⟩
      rw [← hSite ⟨u, hu⟩]
      exact h u hu
  rw [hBefore]
  have hComp := measure_warmTransportClosedEnvironment_candidateShortage_le_canonical b T k v r reg clearance
    cap cap hm (by decide : 0 < 1) (fun u : S ↦ site u.val) (fun _ _ ↦ (0 : Fin 1)) hRadius
    (w := 1 / 4) (R := diameter) (by norm_num) (by norm_num) hDia hDiaSide (by linarith only [hDiaSite])
    (by linarith only [hDiaSite, hr]) (by linarith only [hDiaSite, hr]) hClear hReg hZ hRange hr α
    hε hq hq₁ hScale hSmall hMean quota
  refine hComp.trans ?_
  have h := measure_warmTransportCanonicalCertifiedShortage_le_of_tests b T k v r reg clearance cap α hZ
    Q quota diameter center region hp hTests S hS
  simpa only [Subtype.forall, center, region] using h

end
end BoseEinstein
