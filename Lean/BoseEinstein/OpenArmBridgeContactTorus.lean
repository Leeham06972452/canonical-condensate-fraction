import BoseEinstein.OpenArmBridgeContactIntervals
import BoseEinstein.ConfinementGeometry

/-!
# Local torus interactions of an arm and its bath

In a common local lift with coordinate differences at most half the
side length, the Euclidean coordinate differences equal the circle
distances. The lifted contact bound therefore controls hard exclusions
and the periodized soft pair energy on those overlaps.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {F J Ω : Type*}

private def openArmProject (L : SideLength) (x : Point) : Torus L :=
  fun j ↦ (x j : AddCircle L.val)

private theorem openArm_dist_le_torusDistance (L : SideLength) (x y : Point)
    (hRoom : ∀ j, |x j - y j| ≤ L.val / 2) :
    dist x y ≤ torusDistance L (openArmProject L x) (openArmProject L y) := by
  have hCoord (j : Fin 3) : dist (openArmProject L x j) (openArmProject L y j) = |x j - y j| := by
    change dist ((x j : ℝ) : AddCircle L.val) ((y j : ℝ) : AddCircle L.val) = _
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (by simpa only [abs_of_nonneg L.property.le] using hRoom j)
  rw [dist_eq_norm]
  have hNonneg := (dist_nonneg (x := openArmProject L x 0) (y := openArmProject L y 0)).trans
    (coordinateDist_le_torusDistance L (openArmProject L x) (openArmProject L y) 0)
  apply (pi_norm_le_iff_of_nonneg hNonneg).2
  intro j
  change ‖x j - y j‖ ≤ _
  rw [Real.norm_eq_abs, ← hCoord]
  exact coordinateDist_le_torusDistance L _ _ j

/-- Exact torus contact at one of the allowed equal-phase overlaps. -/
def OpenArmBathMesh.torusContacts (m : OpenArmBathMesh F J) (L : SideLength)
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (radius : ℝ) : Set Ω :=
  {ω | ∃ i s v, m.overlap i s v ∧ torusDistance L
    (openArmProject L (arm ω s)) (openArmProject L (frozen i v)) ≤ radius}

theorem OpenArmBathMesh.torusContacts_subset_lifted (m : OpenArmBathMesh F J) (L : SideLength)
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (good : Set Ω) (radius : ℝ)
    (hRoom : ∀ ω ∈ good, ∀ i s v, m.overlap i s v → ∀ j,
      |arm ω s j - frozen i v j| ≤ L.val / 2) :
    good ∩ m.torusContacts L arm frozen radius ⊆ m.contacts arm frozen radius := by
  rintro ω ⟨hGood, i, s, v, hPhase, hContact⟩
  refine ⟨i, s, v, hPhase, ?_⟩
  exact (openArm_dist_le_torusDistance L (arm ω s) (frozen i v) (hRoom ω hGood i s v hPhase)).trans
    hContact

/-- The physical hard-core factor is one on an accepted arm without a
lifted contact in any overlapping frozen path. -/
theorem OpenArmBathMesh.torusHardWeight_eq_one_of_lift (m : OpenArmBathMesh F J) (L : SideLength)
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (good : Set Ω) (radius : ℝ)
    (hRoom : ∀ ω ∈ good, ∀ i s v, m.overlap i s v → ∀ j,
      |arm ω s j - frozen i v j| ≤ L.val / 2)
    (ω : Ω) (hGood : ω ∈ good) (hAvoid : ω ∉ m.contacts arm frozen radius) :
    (good \ m.torusContacts L arm frozen radius).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := by
  have hAvoidTorus : ω ∉ m.torusContacts L arm frozen radius :=
    fun h ↦ hAvoid (m.torusContacts_subset_lifted L arm frozen good radius hRoom ⟨hGood, h⟩)
  exact indicator_of_mem (show ω ∈ good \ m.torusContacts L arm frozen radius from ⟨hGood, hAvoidTorus⟩) _

/-- The periodized bounded pair potential has zero integrated action on
an accepted arm without a lifted contact in any overlap. -/
theorem OpenArmBathMesh.torusSoftWeight_eq_one_of_lift [Fintype F]
    (m : OpenArmBathMesh F J) (L : SideLength) (w : BoundedRepulsion)
    (phaseLaw : F → Measure (Time × Time)) (hPhase : ∀ i, ∀ᵐ p ∂phaseLaw i, m.overlap i p.1 p.2)
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (good : Set Ω)
    (hRoom : ∀ ω ∈ good, ∀ i s v, m.overlap i s v → ∀ j,
      |arm ω s j - frozen i v j| ≤ L.val / 2)
    (ω : Ω) (hGood : ω ∈ good) (hAvoid : ω ∉ m.contacts arm frozen w.range) :
    openArmBathSoftWeight phaseLaw (fun x y ↦ w.periodize L (openArmProject L x - openArmProject L y))
      arm frozen good ω = 1 := by
  let V (x y : Point) := w.periodize L (openArmProject L x - openArmProject L y)
  have hAvoidTorus : ω ∉ m.torusContacts L arm frozen w.range :=
    fun h ↦ hAvoid (m.torusContacts_subset_lifted L arm frozen good w.range hRoom ⟨hGood, h⟩)
  have hAction (i : F) : (∫ p, V (arm ω p.1) (frozen i p.2) ∂phaseLaw i) = 0 := by
    calc
      _ = ∫ _ : Time × Time, (0 : ℝ) ∂phaseLaw i := by
        apply integral_congr_ae
        filter_upwards [hPhase i] with p hp
        exact boundedRepulsion_periodize_eq_zero_of_range_lt L w _ _
          (lt_of_not_ge fun h ↦ hAvoidTorus ⟨i, p.1, p.2, hp, h⟩)
      _ = 0 := integral_zero _ _
  change openArmBathSoftWeight phaseLaw V arm frozen good ω = 1
  simp [openArmBathSoftWeight, hGood, hAction]

/-- The frozen-bath factor for the chosen physical interaction. -/
def OpenArmBathMesh.torusWeight [Fintype F] (m : OpenArmBathMesh F J) (L : SideLength)
    (interaction : Interaction) (phaseLaw : F → Measure (Time × Time))
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (good : Set Ω) : Ω → ℝ≥0∞ :=
  match interaction with
  | .bounded w =>
    openArmBathSoftWeight phaseLaw (fun x y ↦ w.periodize L (openArmProject L x - openArmProject L y))
      arm frozen good
  | .hardSphere radius =>
    (good \ m.torusContacts L arm frozen radius.val).indicator (fun _ ↦ 1)

theorem OpenArmBathMesh.torusWeight_le_one [Fintype F] (m : OpenArmBathMesh F J) (L : SideLength)
    (interaction : Interaction) (phaseLaw : F → Measure (Time × Time))
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (good : Set Ω) (ω : Ω) :
    m.torusWeight L interaction phaseLaw arm frozen good ω ≤ 1 := by
  cases interaction <;> simp only [torusWeight]
  case bounded w =>
    exact openArmBathSoftWeight_le_one phaseLaw _ (fun _ _ ↦ w.periodize_nonneg L _) arm frozen good ω
  case hardSphere radius => exact indicator_le_self' (fun _ _ ↦ bot_le) ω

theorem OpenArmBathMesh.torusWeight_eq_one_of_lift [Fintype F] (m : OpenArmBathMesh F J)
    (L : SideLength) (interaction : Interaction) (phaseLaw : F → Measure (Time × Time))
    (hPhase : ∀ i, ∀ᵐ p ∂phaseLaw i, m.overlap i p.1 p.2)
    (arm : Ω → Time → Point) (frozen : F → Time → Point) (good : Set Ω)
    (hRoom : ∀ ω ∈ good, ∀ i s v, m.overlap i s v → ∀ j,
      |arm ω s j - frozen i v j| ≤ L.val / 2)
    (ω : Ω) (hGood : ω ∈ good) (hAvoid : ω ∉ m.contacts arm frozen (confinementRange interaction)) :
    m.torusWeight L interaction phaseLaw arm frozen good ω = 1 := by
  cases interaction <;> simp only [torusWeight]
  case bounded w => exact m.torusSoftWeight_eq_one_of_lift L w phaseLaw hPhase arm frozen good hRoom ω hGood hAvoid
  case hardSphere radius => exact m.torusHardWeight_eq_one_of_lift L arm frozen good radius.val hRoom ω hGood hAvoid

/-- The lifted free bridge kernel with the actual frozen-bath interaction
on the torus. The quality loss may include restrictions on the arm
itself. The bath loss is a constant times `u^(11/40)`. -/
theorem OpenArmBathMesh.torusBridgeKernel_bounds_dilute [Fintype F] [Fintype J]
    (m : OpenArmBathMesh F J) (L : SideLength) (interaction : Interaction)
    (phaseLaw : F → Measure (Time × Time)) (hPhase : ∀ i, ∀ᵐ p ∂phaseLaw i, m.overlap i p.1 p.2)
    (t : ℝ) (a x : Point) (frozen : F → Time → Point)
    (good : Set OAI.HardSphere.Bridge.Noise) (hGood : MeasurableSet good)
    (hRoom : ∀ ω ∈ good, ∀ i s v, m.overlap i s v → ∀ j,
      |leg t a x ω s j - frozen i v j| ≤ L.val / 2)
    {u A B r : ℝ} (hu : 0 < u) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hR : r ≤ A * u ^ (4 / 5 : ℝ))
    (hCard : (Fintype.card J : ℝ) ≤ B * u ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, u ^ (1 / 4 : ℝ) ≤ (legVariance t (m.armTime j) : ℝ))
    (hMesh : good ∩ m.contacts (fun β s ↦ leg t a x β s) frozen (confinementRange interaction) ⊆
      ⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen r j)
    (g qualityLoss : ℝ≥0∞) (hQuality : OAI.HardSphere.Bridge.law goodᶜ ≤ qualityLoss) :
    let μ := OAI.HardSphere.Bridge.law
    let w := m.torusWeight L interaction phaseLaw (fun β s ↦ leg t a x β s) frozen good
    let k := g * (∫⁻ β, w β ∂μ)
    g * (1 - (qualityLoss + ENNReal.ofReal
      ((B * (2 * A * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * u ^ (11 / 40 : ℝ)))) ≤ k ∧ k ≤ g :=
  m.bridgeKernel_bounds_dilute t a x frozen good hGood hu hB hr hR hCard hVar hMesh _
    (m.torusWeight_le_one L interaction phaseLaw _ frozen good)
    (m.torusWeight_eq_one_of_lift L interaction phaseLaw hPhase _ frozen good hRoom) g qualityLoss hQuality

end
end BoseEinstein
