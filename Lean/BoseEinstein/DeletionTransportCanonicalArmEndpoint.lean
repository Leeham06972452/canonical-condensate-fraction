import BoseEinstein.DeletionTransportCanonicalBathMatch
import BoseEinstein.BridgePartition
import BoseEinstein.TorusHeatConvolution

/-! # Canonical endpoint comparisons with the retained terminal lift -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The free singleton endpoint factor has the same torus heat kernel in
both arm orientations. -/
theorem bridgeEndpointKernel_free_canonicalArm (L : SideLength) (t : ℝ)
    (a : Torus L) (incoming : Bool) (x : Torus L) :
    bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) (canonicalArmEndpoints L a incoming x) =
      freeTorusHeatKernel L t a x := by
  rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
  cases incoming
  · exact freeTorusHeatKernel_symm L t x a
  · rfl

namespace OpenArmCanonicalInteractionData

variable {L : SideLength} {V E F J : Type*} [DecidableEq V] [Fintype F]
variable (m : OpenArmCanonicalInteractionData L V E F) (interaction : Interaction)

/-- The physical canonical endpoint factor is bounded by the free kernel,
since the regularity, frozen-bath and self factors are at most one. -/
theorem armEndpointFactor_le_freeTorusHeatKernel (anchor : V → Torus L) (incoming : V → Bool)
    (duration : V → ℝ) (v : V) (x : Torus L) :
    m.armEndpointFactor interaction anchor incoming duration v x ≤ freeTorusHeatKernel L (duration v) (anchor v) x := by
  let p := canonicalArmEndpoints L (anchor v) (incoming v) x
  exact (bridgeEndpointKernel_mono_weight ⟨1, L⟩ (duration v) p
    (fun γ ↦ m.individualWeight_le_one interaction v (p, γ))).trans_eq
    (bridgeEndpointKernel_free_canonicalArm L (duration v) (anchor v) (incoming v) x)

set_option maxHeartbeats 1200000 in
/-- The terminal direct contribution is bounded by the canonical endpoint
factor. The winding matches the lifted endpoints, the canonical bath
matches after reversing the outgoing arm clock, and the physical self
factor is exactly one on the tested lift. -/
theorem deletionTerminalArmLiftKernel_le_armEndpointFactor [Fintype J]
    (anchor : V → Torus L) (incoming : V → Bool) (duration : V → ℝ) (v : V) (x : Torus L)
    (a : Point) (ha : anchor v = deletionTerminalArmAnchor L a) (ht : 0 < duration v)
    (G : DeletionArmBathGeometry F J) (phaseLaw : F → Measure (Time × Time))
    {T period r u : ℝ} (hRoom : 20 * r ≤ L.val / 2)
    (hBath : DeletionCanonicalArmBathMatch m v G (incoming v) phaseLaw)
    (hSelf : ∀ n τ, τ ∈ (m.selfTimes v).overlap n →
      ∃ k : ℕ, 0 < k ∧ duration v * |(τ.1 : ℝ) - (τ.2 : ℝ)| = k * period)
    (hSelfPhase : ∀ᵐ τ ∂(m.selfTimes v).phase, ∃ n, τ ∈ (m.selfTimes v).overlap n) :
    let b := deletionTerminalArmEnd L a x
    let p := canonicalArmEndpoints L (anchor v) (incoming v) x
    let good := deletionArmGood (duration v) period a b r u (confinementRange interaction)
    (∀ β ∈ good, (p, deletionArmProjectedLift L (duration v) a b (incoming v) β) ∈ m.good v) →
    deletionTerminalArmLiftKernel G L interaction phaseLaw (duration v) T period r u a x ≤
      m.armEndpointFactor interaction anchor incoming duration v x := by
  intro b p good hGood
  let w (γ : ConfigurationPath 1 L) := m.individualWeight interaction v (p, γ)
  have hw : Measurable w := (m.measurable_individualWeight interaction v).comp measurable_prodMk_left
  have hWinding := deletionArmProjectedLift_le_bridgeEndpointKernel L ht a b (incoming v) hw
  change _ ≤ bridgeEndpointKernel ⟨1, L⟩ (duration v) w
    (canonicalArmEndpoints L (deletionTerminalArmAnchor L a) (incoming v) (deletionTerminalArmAnchor L b)) at hWinding
  rw [show deletionTerminalArmAnchor L b = x from deletionTerminalArmEnd_projects L a x, ← ha] at hWinding
  apply le_trans _ hWinding
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply lintegral_mono
  intro β
  change (G.mesh T u).torusWeight L interaction phaseLaw (fun ω s ↦ leg (duration v) a b ω s)
      G.lift good β ≤ w (deletionArmProjectedLift L (duration v) a b (incoming v) β)
  by_cases hβ : β ∈ good
  · have hSelfOne := deletionArmProjectedLift_selfWeight_eq_one L interaction (m.selfTimes v) (incoming v)
      a b hRoom hSelf hSelfPhase hβ
    have hBathEq := hBath.torusWeight_eq_canonicalBath interaction T u (duration v) a b good β hβ p (hGood β hβ)
    change _ ≤ m.individualWeight interaction v (p, deletionArmProjectedLift L (duration v) a b (incoming v) β)
    rw [hBathEq, individualWeight, hSelfOne, ENNReal.ofReal_one, mul_one]
  · have hZero : (G.mesh T u).torusWeight L interaction phaseLaw (fun ω s ↦ leg (duration v) a b ω s)
        G.lift good β = 0 := by
      cases interaction with
      | bounded w => simp only [OpenArmBathMesh.torusWeight, openArmBathSoftWeight, indicator_of_notMem hβ]
      | hardSphere radius =>
        change (good \ (G.mesh T u).torusContacts L (fun ω s ↦ leg (duration v) a b ω s)
          G.lift radius.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) β = 0
        exact indicator_of_notMem (fun hh ↦ hβ hh.1) _
    rw [hZero]
    exact bot_le

set_option maxHeartbeats 1000000 in
/-- The retained lower bound implies the half-free endpoint bound used
for normalized canonical arm laws when the winding factor is small. -/
theorem armEndpointFactor_halfFree_le_of_terminalBath [Fintype J]
    (anchor : V → Torus L) (incoming : V → Bool) (duration : V → ℝ) (v : V) (x : Torus L)
    (a : Point) (ha : anchor v = deletionTerminalArmAnchor L a)
    (G : DeletionArmBathGeometry F J) (phaseLaw : F → Measure (Time × Time))
    {T period r u C gap frozenBound : ℝ} {allowed : Set (Torus L)} {qualityLoss fraction : ℝ≥0∞}
    (h : DeletionTerminalArmBathControl G L interaction phaseLaw (duration v) T period r u C gap frozenBound
      a allowed qualityLoss) (hx : x ∈ allowed)
    (hDistance : torusDistance L (anchor v) x ≤ 4 * r) (hRoom : 20 * r ≤ L.val / 2)
    (hBath : DeletionCanonicalArmBathMatch m v G (incoming v) phaseLaw)
    (hSelf : ∀ n τ, τ ∈ (m.selfTimes v).overlap n →
      ∃ k : ℕ, 0 < k ∧ duration v * |(τ.1 : ℝ) - (τ.2 : ℝ)| = k * period)
    (hSelfPhase : ∀ᵐ τ ∂(m.selfTimes v).phase, ∃ n, τ ∈ (m.selfTimes v).overlap n)
    (hBudget : fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C u))
    (hWinding : ENNReal.ofReal ((1 + deletionTerminalWindingRemainder L (duration v)) ^ 3) *
      (2 : ℝ≥0∞)⁻¹ ≤ fraction) :
    let b := deletionTerminalArmEnd L a x
    let p := canonicalArmEndpoints L (anchor v) (incoming v) x
    let good := deletionArmGood (duration v) period a b r u (confinementRange interaction)
    (∀ β ∈ good, (p, deletionArmProjectedLift L (duration v) a b (incoming v) β) ∈ m.good v) →
    bridgeEndpointKernel ⟨1, L⟩ (duration v) (fun _ ↦ 1) p * (2 : ℝ≥0∞)⁻¹ ≤
      m.armEndpointFactor interaction anchor incoming duration v x := by
  intro b p good hGood
  let z := torusLocalPosition L (deletionTerminalArmAnchor L a) x
  have hNorm : ‖z‖ ≤ 4 * r := by simpa only [z, norm_torusLocalPosition, ← ha] using hDistance
  have hQuarter (j : Fin 3) : |z j| ≤ L.val / 4 :=
    (abs_position_apply_le_norm z j).trans (hNorm.trans (by linarith [L.property]))
  have hProj (j : Fin 3) : (z j : AddCircle L.val) = x j - deletionTerminalArmAnchor L a j := by
    apply eq_sub_iff_add_eq.mpr
    exact congrFun (torusProjectLocalPosition_torusLocalPosition L (deletionTerminalArmAnchor L a) x) j
  have hUpper := freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding L h.time_pos
    (deletionTerminalArmAnchor L a) x (fun j ↦ z j) hProj hQuarter
  have hDistance' : torusDistance L (deletionTerminalArmAnchor L a) x ≤ 4 * r := ha ▸ hDistance
  have hLo := (h.liftKernel_bounds hx hDistance' hBudget).1
  have hK := m.deletionTerminalArmLiftKernel_le_armEndpointFactor interaction anchor incoming duration
    v x a ha h.time_pos G phaseLaw (T := T) hRoom hBath hSelf hSelfPhase hGood
  change bridgeEndpointKernel ⟨1, L⟩ (duration v) (fun _ ↦ 1)
      (canonicalArmEndpoints L (anchor v) (incoming v) x) * (2 : ℝ≥0∞)⁻¹ ≤ _
  rw [bridgeEndpointKernel_free_canonicalArm, ha]
  calc
    _ ≤ (deletionArmDirectGaussian (duration v) (fun j ↦ z j) *
        ENNReal.ofReal ((1 + deletionTerminalWindingRemainder L (duration v)) ^ 3)) * (2 : ℝ≥0∞)⁻¹ := by
      exact mul_le_mul_of_nonneg_right hUpper bot_le
    _ ≤ fraction * deletionArmDirectGaussian (duration v) (fun j ↦ z j) := by
      rw [mul_assoc, mul_comm fraction]
      exact mul_le_mul_of_nonneg_left hWinding bot_le
    _ ≤ deletionTerminalArmLiftKernel G L interaction phaseLaw (duration v) T period r u a x := hLo
    _ ≤ _ := hK

end OpenArmCanonicalInteractionData
end
end BoseEinstein
