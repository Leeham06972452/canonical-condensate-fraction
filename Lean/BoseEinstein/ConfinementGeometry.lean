import BoseEinstein.LabelledHeat
import BoseEinstein.HardSpherePacking

/-!
# Position rectangles for confined paths

Bounding each real lift in a narrow rectangle lets us track the Brownian
bridge while its projection stays in a separated cube. The volume of a
rectangle away from the seam is its ordinary Euclidean volume.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Maximum interaction distance in the physical torus coordinates. -/
def confinementRange : Interaction → ℝ
  | .bounded w => w.range
  | .hardSphere a => a.val

theorem confinementRange_pos (v : Interaction) : 0 < confinementRange v := by
  cases v with
  | bounded w => exact w.range_pos
  | hardSphere a => exact a.property

theorem liftedCoordinate_project_of_mem_Ico (L : SideLength) {x : ℝ} (hx : x ∈ Ico 0 L.val) :
    liftedCoordinate L (x : AddCircle L.val) = x := by
  have hx' : x ∈ Ico 0 (0 + L.val) := by simpa only [zero_add] using hx
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx')

theorem project_liftedCoordinate (L : SideLength) (x : AddCircle L.val) :
    (liftedCoordinate L x : AddCircle L.val) = x :=
  (AddCircle.equivIco L.val 0).symm_apply_apply x

theorem circleDist_project_le (L : SideLength) (x y : ℝ) :
    dist (x : AddCircle L.val) (y : AddCircle L.val) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem coordinateDist_le_torusDistance (L : SideLength) (x y : Torus L) (j : Fin 3) :
    dist (x j) (y j) ≤ torusDistance L x y := by
  have h := Finset.single_le_sum (f := fun i ↦ dist (x i) (y i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  simpa only [Real.sqrt_sq dist_nonneg, torusDistance] using Real.sqrt_le_sqrt h

private theorem torusDistance_le_periodicImage_norm (L : SideLength) (x y : Torus L) (m : Mode) :
    torusDistance L x y ≤
      ‖(WithLp.toLp 2 (fun j ↦ liftedCoordinate L (x j - y j) + L.val * (m j : ℝ)) : Position)‖ := by
  rw [torusDistance, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ dist_nonneg
  let z := liftedCoordinate L (x j - y j) + L.val * (m j : ℝ)
  have hz : (z : AddCircle L.val) = x j - y j := by
    dsimp only [z]
    rw [AddCircle.coe_add, mul_comm L.val, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, zsmul_zero, add_zero, project_liftedCoordinate]
  change dist (x j) (y j) ≤ ‖z‖
  rw [dist_eq_norm, ← hz]
  exact QuotientAddGroup.norm_mk_le_norm

theorem boundedRepulsion_periodize_eq_zero_of_range_lt (L : SideLength) (w : BoundedRepulsion)
    (x y : Torus L) (h : w.range < torusDistance L x y) :
    w.periodize L (x - y) = 0 := by
  unfold BoundedRepulsion.periodize
  have hz (m : Mode) : w.value (WithLp.toLp 2
      (fun j ↦ liftedCoordinate L ((x - y) j) + L.val * (m j : ℝ))) = 0 :=
    w.zero_outside _ (h.trans_le (torusDistance_le_periodicImage_norm L x y m))
  simp only [hz, tsum_zero]

theorem interactionPathWeight_eq_one_of_separated (b : Box) (v : Interaction) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side)
    (h : ∀ s : Time, ∀ i j : Fin b.particles, i ≠ j →
      confinementRange v < torusDistance b.side (ω s i) (ω s j)) :
    interactionPathWeight b v t ω = 1 := by
  cases v with
  | bounded w =>
    have hE (s : Time) : (Interaction.bounded w).pairEnergy b (ω s) = 0 := by
      unfold Interaction.pairEnergy
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      exact boundedRepulsion_periodize_eq_zero_of_range_lt b.side w _ _
        (h s i j (Finset.mem_filter.1 hj).2.ne)
    change ENNReal.ofReal (softPathWeight b w t ω) = 1
    simp only [softPathWeight, hE, integral_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  | hardSphere a =>
    classical
    have hA : ω ∈ staysAllowed b.particles b.side a.val := by
      intro X hX
      obtain ⟨s, rfl⟩ := hX
      rw [HardSphereCompatibility.allowed_eq b a]
      exact (mem_hardSphereDomain_iff_ne b a.val (ω s)).2 (h s)
    change (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1
    exact Set.indicator_of_mem hA _

/-- The part of a coordinate circle whose chosen lift belongs to an interval. -/
def circleRectangle (L : SideLength) (a c : ℝ) : Set (AddCircle L.val) :=
  liftedCoordinate L ⁻¹' Ioc a c

theorem measurableSet_circleRectangle (L : SideLength) (a c : ℝ) :
    MeasurableSet (circleRectangle L a c) :=
  (measurable_liftedCoordinate L) measurableSet_Ioc

theorem volume_circleRectangle (L : SideLength) {a c : ℝ} (ha : 0 ≤ a) (hc : c < L.val) :
    volume (circleRectangle L a c) = ENNReal.ofReal (c - a) := by
  let π (z : ℝ) := (z : AddCircle L.val)
  have hπ : Measurable π := AddCircle.measurable_mk'
  have hQ := (AddCircle.measurePreserving_mk L.val 0).map_eq
  change (volume.restrict (Ioc 0 (0 + L.val))).map π = volume at hQ
  rw [← hQ, Measure.map_apply hπ (measurableSet_circleRectangle L a c),
    Measure.restrict_apply (hπ (measurableSet_circleRectangle L a c)), zero_add]
  have hz : π ⁻¹' circleRectangle L a c ∩ Ioc 0 L.val = Ioc a c := by
    ext z
    constructor
    · rintro ⟨h, hlo, hhi⟩
      have hh : liftedCoordinate L (π z) ∈ Ioc a c := h
      have hne : z ≠ L.val := by
        intro he
        subst z
        have h0 := liftedCoordinate_project_of_mem_Ico L (show (0 : ℝ) ∈ Ico 0 L.val from ⟨le_rfl, L.property⟩)
        change liftedCoordinate L (L.val : AddCircle L.val) ∈ Ioc a c at hh
        have h0' : liftedCoordinate L (0 : AddCircle L.val) = 0 := by
          simpa only [AddCircle.coe_zero] using h0
        rw [AddCircle.coe_period, h0'] at hh
        exact (not_lt_of_ge ha) hh.1
      rwa [liftedCoordinate_project_of_mem_Ico L ⟨hlo.le, lt_of_le_of_ne hhi hne⟩] at hh
    · intro h
      have h0 : 0 < z := ha.trans_lt h.1
      have hz : z < L.val := h.2.trans_lt hc
      refine ⟨?_, h0, hz.le⟩
      change liftedCoordinate L (π z) ∈ Ioc a c
      rwa [liftedCoordinate_project_of_mem_Ico L ⟨h0.le, hz⟩]
  rw [hz, Real.volume_Ioc]

/-- A labelled configuration rectangle in the real lifts of its position coordinates. -/
def configurationRectangle (b : Box) (a c : LiftedConfiguration b) : Set (Configuration b) :=
  univ.pi (fun i ↦ univ.pi (fun j ↦ circleRectangle b.side (a i j) (c i j)))

theorem measurableSet_configurationRectangle (b : Box) (a c : LiftedConfiguration b) :
    MeasurableSet (configurationRectangle b a c) :=
  MeasurableSet.univ_pi (fun i ↦ MeasurableSet.univ_pi
    (fun j ↦ measurableSet_circleRectangle b.side (a i j) (c i j)))

theorem volume_configurationRectangle (b : Box) (a c : LiftedConfiguration b)
    (ha : ∀ i j, 0 ≤ a i j) (hc : ∀ i j, c i j < b.side.val) :
    volume (configurationRectangle b a c) =
      ∏ i : Fin b.particles, ∏ j : Fin 3, ENNReal.ofReal (c i j - a i j) := by
  rw [configurationRectangle, volume_pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [volume_pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  exact volume_circleRectangle b.side (ha i j) (hc i j)

end
end BoseEinstein
