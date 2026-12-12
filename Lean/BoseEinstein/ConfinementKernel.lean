import BoseEinstein.ConfinementBridge
import BoseEinstein.ConfinementGeometry
import BoseEinstein.KernelOperator

/-!
# Heat-kernel lower bound for confined paths

Choose two endpoint rectangles in the interior of each small cube, with
the second rectangle to the right of the first in every coordinate.
The zero winding then gives the ordinary Euclidean displacement.
Both the Gaussian displacement density and the pinned noise probability
have uniform lower bounds in units of the thermal scale.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Width of a single thermal subcube for the half-period bridge. -/
def confinementWidth (t : ℝ) : ℝ :=
  Real.sqrt (2 * t) / 100

theorem confinementWidth_pos {t : ℝ} (ht : 0 < t) : 0 < confinementWidth t :=
  div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)

/-- The endpoints of a short positive displacement within the thermal subcube. -/
def confinementLeft (b : Box) (t : ℝ) (c : LiftedConfiguration b) : Set (Configuration b) :=
  configurationRectangle b (fun i j ↦ c i j - confinementWidth t / 4)
    (fun i j ↦ c i j - confinementWidth t / 8)

/-- The right endpoint rectangle for the zero winding. -/
def confinementRight (b : Box) (t : ℝ) (c : LiftedConfiguration b) : Set (Configuration b) :=
  configurationRectangle b (fun i j ↦ c i j + confinementWidth t / 8)
    (fun i j ↦ c i j + confinementWidth t / 4)

theorem measurableSet_confinementLeft (b : Box) (t : ℝ) (c : LiftedConfiguration b) :
    MeasurableSet (confinementLeft b t c) := measurableSet_configurationRectangle b _ _

theorem measurableSet_confinementRight (b : Box) (t : ℝ) (c : LiftedConfiguration b) :
    MeasurableSet (confinementRight b t c) := measurableSet_configurationRectangle b _ _

private theorem mem_confinementLeft_at (b : Box) (t : ℝ) (c : LiftedConfiguration b)
    {X : Configuration b} (hX : X ∈ confinementLeft b t c) (i : Fin b.particles) (j : Fin 3) :
    liftConfiguration b X i j ∈ Ioc (c i j - confinementWidth t / 4) (c i j - confinementWidth t / 8) :=
  Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hX i) j

private theorem mem_confinementRight_at (b : Box) (t : ℝ) (c : LiftedConfiguration b)
    {X : Configuration b} (hX : X ∈ confinementRight b t c) (i : Fin b.particles) (j : Fin 3) :
    liftConfiguration b X i j ∈ Ioc (c i j + confinementWidth t / 8) (c i j + confinementWidth t / 4) :=
  Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hX i) j

/-- Centers that are at least half a thermal width away from the chart seam. -/
def confinementInterior (b : Box) (t : ℝ) (c : LiftedConfiguration b) : Prop :=
  ∀ i j, confinementWidth t / 2 ≤ c i j ∧ c i j + confinementWidth t / 2 < b.side.val

private theorem volume_confinementLeft (b : Box) {t : ℝ} (ht : 0 < t)
    (c : LiftedConfiguration b) (hc : confinementInterior b t c) :
    volume (confinementLeft b t c) = ENNReal.ofReal (confinementWidth t / 8) ^ (b.particles * 3) := by
  have hw := confinementWidth_pos ht
  unfold confinementLeft
  rw [volume_configurationRectangle b _ _ (fun i j ↦ by linarith [(hc i j).1])
    (fun i j ↦ by linarith [(hc i j).2])]
  simp only [show ∀ x w : ℝ, (x - w / 8) - (x - w / 4) = w / 8 from fun x w ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

private theorem volume_confinementRight (b : Box) {t : ℝ} (ht : 0 < t)
    (c : LiftedConfiguration b) (hc : confinementInterior b t c) :
    volume (confinementRight b t c) = ENNReal.ofReal (confinementWidth t / 8) ^ (b.particles * 3) := by
  have hw := confinementWidth_pos ht
  unfold confinementRight
  rw [volume_configurationRectangle b _ _ (fun i j ↦ by linarith [(hc i j).1])
    (fun i j ↦ by linarith [(hc i j).2])]
  simp only [show ∀ x w : ℝ, (x + w / 4) - (x + w / 8) = w / 8 from fun x w ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

theorem volume_confinementEndpointRectangle (b : Box) {t : ℝ} (ht : 0 < t)
    (c : LiftedConfiguration b) (hc : confinementInterior b t c) :
    EndpointVolume b (confinementLeft b t c ×ˢ confinementRight b t c) =
      (ENNReal.ofReal (confinementWidth t / 8) ^ (b.particles * 3)) ^ 2 := by
  rw [Measure.prod_prod, volume_confinementLeft b ht c hc, volume_confinementRight b ht c hc, pow_two]

/-- Separation of the particles whenever all coordinates stay in their respective subcubes. -/
def confinementSeparated (b : Box) (v : Interaction) (t : ℝ) (c : LiftedConfiguration b) : Prop :=
  ∀ X : LiftedConfiguration b, (∀ i j, |X i j - c i j| ≤ confinementWidth t / 2) →
    ∀ i j : Fin b.particles, i ≠ j →
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j)

private theorem confinement_winding_zero (b : Box) {t : ℝ} (ht : 0 < t) (c : LiftedConfiguration b)
    {p : LabelledEndpoints b} (hX : p.1 ∈ confinementLeft b t c)
    (hY : p.2 ∈ confinementRight b t c) (i : Direction b) :
    windingDisplacement b p 0 i =
      liftConfiguration b p.2 i.1 i.2 - liftConfiguration b p.1 i.1 i.2 := by
  let x := liftConfiguration b p.1 i.1 i.2
  let y := liftConfiguration b p.2 i.1 i.2
  have hx := mem_confinementLeft_at b t c hX i.1 i.2
  have hy := mem_confinementRight_at b t c hY i.1 i.2
  have hw := confinementWidth_pos ht
  have hxy : x ≤ y := by linarith [hx.2, hy.1]
  have hx0 : 0 ≤ x := (liftedCoordinate_mem_Ico b.side (p.1 i.1 i.2)).1
  have hyL : y < b.side.val := (liftedCoordinate_mem_Ico b.side (p.2 i.1 i.2)).2
  have hz : y - x ∈ Ico 0 b.side.val := ⟨sub_nonneg.mpr hxy, by linarith⟩
  have hcoe : ((y - x : ℝ) : AddCircle b.side.val) = p.2 i.1 i.2 - p.1 i.1 i.2 := by
    rw [AddCircle.coe_sub]
    exact congrArg₂ (· - ·) (project_liftedCoordinate b.side (p.2 i.1 i.2))
      (project_liftedCoordinate b.side (p.1 i.1 i.2))
  change liftedCoordinate b.side (p.2 i.1 i.2 - p.1 i.1 i.2) +
    ((0 : ℤ) : ℝ) * b.side.val = y - x
  rw [← hcoe, liftedCoordinate_project_of_mem_Ico b.side hz]
  simp

/-- Probability of a pinned noise path of radius one quarter of a thermal subcube. -/
def confinementNoiseMass : ℝ≥0∞ :=
  bridgeLaw (Metric.ball (0 : C(Time, ℝ)) (1 / 400))

theorem confinementNoiseMass_pos : 0 < confinementNoiseMass :=
  bridgeLaw_measure_ball_zero_pos (by norm_num)

theorem confinementNoiseMass_ne_top : confinementNoiseMass ≠ ∞ :=
  measure_ne_top _ _

private theorem confinement_trajectory_weight (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (c : LiftedConfiguration b) (hc : confinementSeparated b v t c)
    {p : LabelledEndpoints b} (hx : p.1 ∈ confinementLeft b t c) (hy : p.2 ∈ confinementRight b t c)
    (β : CoordinatePaths b.particles) (hβ : ∀ i : Direction b, ‖β i‖ ≤ 1 / 400) :
    interactionPathWeight b v t (bridgeTrajectory b t ((windingDisplacement b p 0, β), p.1)) = 1 := by
  let x := liftConfiguration b p.1
  let y := liftConfiguration b p.2
  let w := confinementWidth t
  let R := Real.sqrt (2*t)
  let Y (s : Time) (i : Fin b.particles) (j : Fin 3) : ℝ :=
    x i j + (s : ℝ) * (y i j - x i j) + R * β (i,j) s
  have hY (s : Time) :
      bridgeTrajectory b t ((windingDisplacement b p 0, β), p.1) s = projectConfiguration b (Y s) := by
    funext i j
    change p.1 i j + (((s : ℝ) * windingDisplacement b p 0 (i,j) + R * β (i,j) s : ℝ) :
      AddCircle b.side.val) = (Y s i j : AddCircle b.side.val)
    rw [confinement_winding_zero b ht c hx hy]
    have hYC : Y s i j = x i j + ((s : ℝ) * (y i j - x i j) + R * β (i,j) s) := by
      dsimp only [Y]
      ring
    have hxP : (x i j : AddCircle b.side.val) = p.1 i j := project_liftedCoordinate b.side (p.1 i j)
    rw [hYC, AddCircle.coe_add b.side.val (x i j), hxP]
  apply interactionPathWeight_eq_one_of_separated
  intro s
  rw [hY]
  apply hc
  intro i j
  have hX := mem_confinementLeft_at b t c hx i j
  have hY' := mem_confinementRight_at b t c hy i j
  have hw : 0 < w := confinementWidth_pos ht
  have hx' : |x i j - c i j| ≤ w / 4 := by
    apply abs_le.mpr
    exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hy' : |y i j - c i j| ≤ w / 4 := by
    apply abs_le.mpr
    exact ⟨by linarith [hY'.1], by linarith [hY'.2]⟩
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hnoise : |R * β (i,j) s| ≤ w / 4 := by
    rw [abs_mul, abs_of_nonneg hR, ← Real.norm_eq_abs]
    calc
      _ ≤ R * (1 / 400) := mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_coe_le_norm _ _).trans (hβ (i,j))) hR
      _ = _ := by dsimp only [R, w, confinementWidth]; ring
  have hs0 : 0 ≤ (s : ℝ) := s.property.1
  have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  have hrewrite : Y s i j - c i j =
      ((1 - s.val) * (x i j - c i j) + s.val * (y i j - c i j)) + R * β (i,j) s := by
    dsimp only [Y]
    ring
  rw [hrewrite]
  calc
    _ ≤ |(1 - s.val) * (x i j - c i j)| + |s.val * (y i j - c i j)| + |R * β (i,j) s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 - s.val) * (w / 4) + s.val * (w / 4) + w / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hs1]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx' hs1)
        (mul_le_mul_of_nonneg_left hy' hs0)) hnoise
    _ = _ := by ring

/-- A lower bound for the normal density at unit scaled distance. -/
def confinementGaussianConstant : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)

theorem confinementGaussianConstant_pos : 0 < confinementGaussianConstant := by
  unfold confinementGaussianConstant
  positivity

private theorem confined_gaussianPDF_lower {t : ℝ} (ht : 0 < t) (z : ℝ)
    (hz : |z| ≤ Real.sqrt (2*t)) :
    ENNReal.ofReal (confinementGaussianConstant / Real.sqrt (2*t)) ≤
      gaussianPDF 0 (2 * t).toNNReal z := by
  apply ENNReal.ofReal_le_ofReal
  have ht' : 0 < 2 * t := by positivity
  have hsq : z ^ 2 ≤ 2 * t := by
    simpa only [sq_abs, Real.sq_sqrt ht'.le] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hExp : -1 ≤ -z ^ 2 / (2 * (2 * t)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (2 * t))).2
    linarith
  rw [gaussianPDFReal, Real.coe_toNNReal _ ht'.le, sub_zero,
    Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) * Real.pi), mul_inv, confinementGaussianConstant]
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1) / Real.sqrt (2 * t) =
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * t))⁻¹ * Real.exp (-1) by
      rw [div_eq_mul_inv]; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

theorem bridgeEndpointKernel_confinement_lower (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (c : LiftedConfiguration b) (hc : confinementSeparated b v t c)
    {p : LabelledEndpoints b} (hx : p.1 ∈ confinementLeft b t c) (hy : p.2 ∈ confinementRight b t c) :
    (ENNReal.ofReal (confinementGaussianConstant / Real.sqrt (2*t)) * confinementNoiseMass) ^
        (b.particles * 3) ≤ bridgeEndpointKernel b t (interactionPathWeight b v t) p := by
  let z := windingDisplacement b p 0
  have hZ (i : Direction b) : |z i| ≤ Real.sqrt (2*t) := by
    change |windingDisplacement b p 0 i| ≤ Real.sqrt (2*t)
    rw [confinement_winding_zero b ht c hx hy]
    have hX := mem_confinementLeft_at b t c hx i.1 i.2
    have hY := mem_confinementRight_at b t c hy i.1 i.2
    have hR := Real.sqrt_nonneg (2*t)
    dsimp only [confinementWidth] at hX hY
    exact abs_le.mpr ⟨by linarith [hX.2, hY.1], by linarith [hX.1, hY.2]⟩
  have hpdf : ENNReal.ofReal (confinementGaussianConstant / Real.sqrt (2*t)) ^
      (b.particles * 3) ≤ displacementPDF b t z := by
    unfold displacementPDF
    rw [← show Fintype.card (Direction b) = b.particles * 3 by
      simp [Direction, Fintype.card_prod], ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ ↦ confined_gaussianPDF_lower ht (z i) (hZ i))
  let E : Set (CoordinatePaths b.particles) := univ.pi (fun _ ↦ Metric.ball 0 (1 / 400))
  have hEm : MeasurableSet E := MeasurableSet.univ_pi (fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hE : coordinateBridge b.particles E = confinementNoiseMass ^ (b.particles * 3) := by
    unfold coordinateBridge
    change Measure.pi (fun _ : Direction b ↦ bridgeLaw)
      (univ.pi fun _ ↦ Metric.ball 0 (1 / 400)) = _
    rw [Measure.pi_pi]
    simp [confinementNoiseMass, Finset.prod_const, Fintype.card_prod, Direction]
  have hbridge : confinementNoiseMass ^ (b.particles * 3) ≤
      bridgeWeightAverage b t (interactionPathWeight b v t) p.1 z := by
    rw [← hE, ← one_mul (coordinateBridge b.particles E), ← lintegral_indicator_const hEm]
    unfold bridgeWeightAverage
    apply lintegral_mono
    intro β
    by_cases hβ : β ∈ E
    · rw [Set.indicator_of_mem hβ]
      have hb (i : Direction b) : ‖β i‖ ≤ 1 / 400 := by
        have hi := Set.mem_univ_pi.mp hβ i
        exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hi)
      exact (confinement_trajectory_weight b v ht c hc hx hy β hb).ge
    · rw [Set.indicator_of_notMem hβ]
      exact bot_le
  rw [mul_pow]
  refine (mul_le_mul' hpdf hbridge).trans ?_
  exact ENNReal.le_tsum (f := fun n : Direction b → ℤ ↦
    displacementPDF b t (windingDisplacement b p n) *
      bridgeWeightAverage b t (interactionPathWeight b v t) p.1 (windingDisplacement b p n)) 0

end
end BoseEinstein
