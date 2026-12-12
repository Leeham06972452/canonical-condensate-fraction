import BoseEinstein.DeletionTransportArmBathFromGeometry
import BoseEinstein.DeletionTransportPhysicalTerminalPair

/-! # The frozen-bath arm in the terminal anchor chart -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal

noncomputable section

/-- The projection of a Euclidean arm anchor. -/
def deletionTerminalArmAnchor (L : SideLength) (a : Point) : Torus L :=
  fun j ↦ (a j : AddCircle L.val)

/-- Lift the terminal endpoint in the centered chart around the given
Euclidean anchor. -/
def deletionTerminalArmEnd (L : SideLength) (a : Point) (x : Torus L) : Point :=
  fun j ↦ a j + torusLocalPosition L (deletionTerminalArmAnchor L a) x j

theorem deletionTerminalArmEnd_projects (L : SideLength) (a : Point) (x : Torus L) :
    deletionTerminalArmAnchor L (deletionTerminalArmEnd L a x) = x := by
  funext j
  change ((a j + torusLocalPosition L (deletionTerminalArmAnchor L a) x j : ℝ) : AddCircle L.val) = x j
  rw [add_comm, AddCircle.coe_add]
  exact congrFun (torusProjectLocalPosition_torusLocalPosition L (deletionTerminalArmAnchor L a) x) j

theorem deletionTerminalArmEnd_sub (L : SideLength) (a : Point) (x : Torus L) :
    (fun j ↦ deletionTerminalArmEnd L a x j - a j) =
      fun j ↦ torusLocalPosition L (deletionTerminalArmAnchor L a) x j := by
  funext j
  exact add_sub_cancel_left (a j) _

variable {F J : Type*}

/-- The physical contribution of the direct lift with both admissibility
and the frozen-bath interaction included. -/
def deletionTerminalArmLiftKernel [Fintype F] [Fintype J]
    (G : DeletionArmBathGeometry F J) (L : SideLength) (interaction : Interaction)
    (phaseLaw : F → Measure (Time × Time)) (t T period r u : ℝ) (a : Point) (x : Torus L) : ℝ≥0∞ :=
  let b := deletionTerminalArmEnd L a x
  (G.mesh T u).retainedLiftedKernel L interaction phaseLaw t a b G.lift
    (deletionArmGood t period a b r u (confinementRange interaction))

/-- The frozen-bath comparisons for the terminal anchor chart. The frozen
pieces and their clocks stay fixed as the terminal endpoint varies. -/
structure DeletionTerminalArmBathControl [Fintype J]
    (G : DeletionArmBathGeometry F J) (L : SideLength) (interaction : Interaction)
    (phaseLaw : F → Measure (Time × Time)) (t T period r u C gap frozenBound : ℝ)
    (a : Point) (allowed : Set (Torus L)) (qualityLoss : ℝ≥0∞) : Prop where
  phase : ∀ i, ∀ᵐ p ∂phaseLaw i, G.overlap i p.1 p.2
  time_pos : 0 < t
  time_le : t ≤ T
  dilute_pos : 0 < u
  dilute_le : u ≤ 1
  width_nonneg : 0 ≤ r
  coarse : u ^ (1 / 4 : ℝ) ≤ t
  coarse_drift : 6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20)
  fine_drift : 6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2)
  duration : ∀ i, 0 ≤ G.duration i ∧ G.duration i ≤ T
  regular : ∀ i, MarkedSegment.RegularPiece u (G.frozen i) (Icc 0 (G.duration i))
  covers : ∀ x ∈ allowed, G.Covers t u gap a (deletionTerminalArmEnd L a x)
  separated : confinementRange interaction + 2 * (u ^ (1 / 16 : ℝ) / 10) < gap
  radius : confinementRange interaction ≤ u ^ (4 / 5 : ℝ)
  arm_clock : ∀ i (s q : Time), |(G.armClock i s : ℝ) - (G.armClock i q : ℝ)| ≤ |(s : ℝ) - (q : ℝ)|
  frozen_clock : ∀ i (s q : Time),
    |(G.frozenClock i s : ℝ) - (G.frozenClock i q : ℝ)| ≤ |(s : ℝ) - (q : ℝ)|
  interior : ∀ i q, u ^ (1 / 4 : ℝ) / t ≤ (G.armClock i q : ℝ) ∧
    u ^ (1 / 4 : ℝ) / t ≤ 1 - (G.armClock i q : ℝ)
  common_lift : ∀ i s v, G.overlap i s v → openArmLiftedNorm (G.lift i v - a) ≤ frozenBound
  box_room : 10 * r + frozenBound ≤ L.val / 2
  sample_count : (Fintype.card J : ℝ) ≤ C
  quality : ∀ x ∈ allowed,
    OAI.HardSphere.Bridge.law
      (deletionArmGood t period a (deletionTerminalArmEnd L a x) r u (confinementRange interaction))ᶜ ≤ qualityLoss

/-- The lower bound on a lifted terminal arm uses the direct Gaussian in
the same chart as the upper winding estimate. -/
theorem DeletionTerminalArmBathControl.liftKernel_bounds [Fintype F] [Fintype J]
    {G : DeletionArmBathGeometry F J} {L : SideLength} {interaction : Interaction}
    {phaseLaw : F → Measure (Time × Time)} {t T period r u C gap frozenBound : ℝ}
    {a : Point} {allowed : Set (Torus L)} {qualityLoss : ℝ≥0∞}
    (h : DeletionTerminalArmBathControl G L interaction phaseLaw t T period r u C gap frozenBound a
      allowed qualityLoss) {x : Torus L} (hx : x ∈ allowed)
    (hDistance : torusDistance L (deletionTerminalArmAnchor L a) x ≤ 4 * r)
    {fraction : ℝ≥0∞} (hFraction : fraction ≤ 1 - (qualityLoss + DeletionArmBathGeometry.bathLoss T C u)) :
    fraction * deletionArmDirectGaussian t (torusLocalPosition L (deletionTerminalArmAnchor L a) x) ≤
        deletionTerminalArmLiftKernel G L interaction phaseLaw t T period r u a x ∧
      deletionTerminalArmLiftKernel G L interaction phaseLaw t T period r u a x ≤
        freeTorusHeatKernel L t (deletionTerminalArmAnchor L a) x := by
  let b := deletionTerminalArmEnd L a x
  have hChord : openArmLiftedNorm (b - a) ≤ 6 * r := by
    change ‖(WithLp.toLp 2 (fun j ↦ b j - a j) : Position)‖ ≤ 6 * r
    rw [deletionTerminalArmEnd_sub]
    change ‖torusLocalPosition L (deletionTerminalArmAnchor L a) x‖ ≤ 6 * r
    rw [norm_torusLocalPosition]
    exact hDistance.trans (by linarith [h.width_nonneg])
  have hKernel := G.retainedLiftedKernel_bounds L interaction phaseLaw h.phase a b h.time_pos h.time_le
    h.dilute_pos h.dilute_le h.width_nonneg hChord h.coarse h.coarse_drift h.fine_drift h.duration h.regular
    (h.covers x hx) h.separated h.radius h.arm_clock h.frozen_clock h.interior h.common_lift h.box_room
    h.sample_count qualityLoss fraction (h.quality x hx) hFraction
  change fraction * deletionArmDirectGaussian t (fun j ↦ b j - a j) ≤ _ ∧
    _ ≤ freeTorusHeatKernel L t (deletionTerminalArmAnchor L a) (deletionTerminalArmAnchor L b) at hKernel
  rw [deletionTerminalArmEnd_sub, deletionTerminalArmEnd_projects] at hKernel
  exact hKernel

/-- The paired reverse-Jensen estimate with the one-arm lower comparisons
supplied by the frozen bath. Each physical arm kernel may include other
lifts, provided it dominates the retained direct lift and is bounded by
the free torus kernel. -/
theorem deletionTerminalPairedSummand_le_mean_of_frozenBath
    {F J : Fin 2 → Type*} [∀ i, Fintype (F i)] [∀ i, Fintype (J i)]
    (L : SideLength) (interaction : Interaction) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n) {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2)
    (G : (i : Fin 2) → DeletionArmBathGeometry (F i) (J i))
    (phaseLaw : (i : Fin 2) → F i → Measure (Time × Time))
    (t durationCap period C gap frozenBound : Fin 2 → ℝ) (a : Fin 2 → Point)
    (K : Fin 2 → Torus L → ℝ≥0∞) (hK : ∀ i, Measurable (K i))
    {B : Type*} (fixed : Finset B) (center : B → Torus L) {s t₀ u : ℝ}
    (hs : 0 ≤ s) (ht₀ : 0 < t₀) {d : ℕ}
    (qualityLoss : Fin 2 → ℝ≥0∞) (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i)
    (hBudget : ∀ i, ENNReal.ofReal (fraction i) ≤
      1 - (qualityLoss i + DeletionArmBathGeometry.bathLoss (durationCap i) (C i) u)) :
    let r := torusMeshWidth L m
    let T := torusTerminalCube L site w sub
    let allowed := deletionRetainedFixedAllowed L fixed center s
    let anchor i := deletionTerminalArmAnchor L (a i)
    let μ := terminalEndpointMeasure volume T
    let δ := (d : ℝ) * (4 * Real.pi * s ^ 3) / (volume : Measure (Torus L)).real T
    let D := deletionTerminalPairFactor t₀ (fun i ↦ deletionTerminalWindingRemainder L (t i)) fraction δ
    let f := deletionTerminalPairedSummand L allowed K
    s ≤ r → (∀ i, t₀ * r ^ 2 ≤ t i) → 4 * r ≤ L.val / 4 →
      2 * torusTerminalCubeWidth L m n w ≤ t₀ ^ 2 * r → δ < 1 →
      (fixed.filter fun j ↦ torusDistance L (anchor 0) (center j) ≤ 7 * r).card ≤ d →
      anchor 0 ∈ torusMeshCell L site → torusDistance L (anchor 0) (anchor 1) ≤ r →
      (∀ i, DeletionTerminalArmBathControl (G i) L interaction (phaseLaw i) (t i) (durationCap i)
        (period i) r u (C i) (gap i) (frozenBound i) (a i) (T ∩ allowed) (qualityLoss i)) →
      (∀ i x, x ∈ T → K i x ≤ freeTorusHeatKernel L (t i) (anchor i) x) →
      (∀ i x, x ∈ T ∩ allowed → deletionTerminalArmLiftKernel (G i) L interaction (phaseLaw i)
        (t i) (durationCap i) (period i) r u (a i) x ≤ K i x) →
      Integrable f μ ∧ (∀ x ∈ T, f x ≤ D * ∫ y, f y ∂μ) ∧
        Real.sqrt ((∫ x, f x ∂μ) / D) ≤ ∫ x, Real.sqrt (f x) ∂μ := by
  intro r T allowed anchor μ δ D f hsr ht hSide hWidth hδ hCount hHome hPair hControl hUpper hLift
  have hDistance := terminalCube_retainedAnchors_distance_le L hm hn site sub hw₀ hw.le anchor hHome hPair
  apply deletionTerminalPairedSummand_le_mean L hm hn site sub hw₀ hw t anchor K hK fixed center
    hs ht₀ fraction hFraction hsr ht hSide hWidth hδ hCount hDistance hUpper
  intro i x hx hxAllowed
  have hBath := (hControl i).liftKernel_bounds ⟨hx, hxAllowed⟩ (hDistance i x hx) (hBudget i)
  exact hBath.1.trans (hLift i x ⟨hx, hxAllowed⟩)

end
end BoseEinstein
