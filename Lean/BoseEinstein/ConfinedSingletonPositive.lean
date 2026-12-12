import BoseEinstein.HardSphereVacancyInsertion
import BoseEinstein.ZeroWindingCycle
import BoseEinstein.ConfinementBridge

/-!
# A positive uniform weight for a confined free singleton

The zero-winding part already has positive weight. It suffices to put
the root in a fixed chart rectangle and its Euclidean bridge in a
small supremum-norm ball.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

private def confinedRootRectangle (L : SideLength) (z : Torus L) (r : ℝ) : Set (Torus L) :=
  (fun x : Torus L ↦ x - z) ⁻¹' univ.pi (fun _ ↦ circleRectangle L 0 r)

private theorem volume_confinedRootRectangle (L : SideLength) (z : Torus L) {r : ℝ} (hr : r < L.val) :
    (volume : Measure (Torus L)) (confinedRootRectangle L z r) = ENNReal.ofReal r ^ 3 := by
  let _ : ∀ _ : Fin 3, (volume : Measure (AddCircle L.val)).IsAddHaarMeasure :=
    fun _ ↦ circleVolume_isAddHaarMeasure L
  let _ : (volume : Measure (Torus L)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  have hμ := measurePreserving_add_right (volume : Measure (Torus L)) (-z)
  let U := univ.pi (fun _ : Fin 3 ↦ circleRectangle L 0 r)
  have hU : MeasurableSet U :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_circleRectangle L 0 r
  have hrm := hμ.measure_preimage hU.nullMeasurableSet
  have hPre : confinedRootRectangle L z r = (fun x : Torus L ↦ x + -z) ⁻¹' U := by
    simp only [confinedRootRectangle, sub_eq_add_neg, U]
  rw [hPre, hrm]
  change (volume : Measure (Torus L)) (univ.pi (fun _ : Fin 3 ↦ circleRectangle L 0 r)) = _
  rw [volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hRect : (volume : Measure (AddCircle L.val)) (circleRectangle L 0 r) = ENNReal.ofReal r := by
    simpa only [sub_zero] using (volume_circleRectangle L (a := 0) le_rfl hr)
  rw [hRect]

private theorem dist_le_of_mem_confinedRootRectangle (L : SideLength) (z : Torus L) {r : ℝ}
    {x : Torus L} (hx : x ∈ confinedRootRectangle L z r) (a : Fin 3) :
    dist (x a) (z a) ≤ r := by
  have h : liftedCoordinate L (x a - z a) ∈ Ioc 0 r :=
    mem_univ_pi.mp (show x - z ∈ univ.pi (fun _ ↦ circleRectangle L 0 r) from hx) a
  have hquot := circleDist_project_le L (liftedCoordinate L (x a - z a)) 0
  rw [project_liftedCoordinate, AddCircle.coe_zero, dist_zero_right, sub_zero,
    abs_of_nonneg h.1.le, ← dist_eq_norm] at hquot
  exact hquot.trans h.2

private theorem torusDistance_lt_of_coordinateDist_le (L : SideLength) (x y : Torus L)
    {r : ℝ} (hr : 0 < r) (h : ∀ a : Fin 3, dist (x a) (y a) ≤ r / 6) :
    torusDistance L x y < r := by
  unfold torusDistance
  have hSq : (∑ a : Fin 3, dist (x a) (y a) ^ 2) ≤ 3 * (r / 6) ^ 2 := by
    calc
      _ ≤ ∑ _a : Fin 3, (r / 6) ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ dist_nonneg (h a) _
      _ = _ := by simp
  apply (Real.sqrt_lt' hr).mpr
  exact hSq.trans_lt (by nlinarith [sq_pos_of_pos hr])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- A confined singleton has a strictly positive weight uniformly in
the center and in all sufficiently large tori. -/
theorem exists_freeSingletonLoopMeasure_confined_lower {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ b : Box, r / 12 < b.side.val → ∀ z : Torus b.side,
      c ≤ freeSingletonLoopMeasure b t (confinedSingletonEvent b t r z) := by
  let δ := r / 12
  let s := Real.sqrt (2 * ((2 * 1 : ℕ) * t))
  let D := Metric.ball (0 : C(Time, ℝ)) (δ / s)
  let H := ENNReal.ofReal ((Real.sqrt (4 * Real.pi * ((2 * 1 : ℕ) * t)))⁻¹ ^ 3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 0 < s := by unfold s; positivity
  have hN : 0 < bridgeLaw D := bridgeLaw_measure_ball_zero_pos (div_pos hδ hs)
  have hH : 0 < H := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨H * ENNReal.ofReal δ ^ 3 * (bridgeLaw D) ^ 3, by positivity, ?_⟩
  intro b hL z
  let L := b.side
  let U := confinedRootRectangle L z δ
  let V := univ.pi (fun _ : Fin 3 ↦ D)
  let μ := (uniformInsertedRoot L).prod OAI.HardSphere.Bridge.law
  let A := confinedSingletonEvent b t r z
  let F := zeroWindingCycleSample b t (k := 1) Nat.one_pos
  have hEnd : ∀ᵐ β : OAI.HardSphere.Bridge.Noise ∂OAI.HardSphere.Bridge.law,
      ∀ a : Fin 3, β a 0 = 0 ∧ β a 1 = 0 :=
    ae_all_iff.mpr fun a ↦
      (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).quasiMeasurePreserving.ae bridge_endpoints
  have hMass : μ (U ×ˢ V) ≤ μ (F ⁻¹' A) := by
    apply measure_mono_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hEnd] with p hp hpE
    have hpU : p.1 ∈ U := hpE.1
    have hpV : ∀ a : Fin 3, p.2 a ∈ D := mem_univ_pi.mp hpE.2
    have hPos (u : Time) : torusDistance L (zeroWindingCyclePos b t 1 p.1 p.2 u) z < r := by
      apply torusDistance_lt_of_coordinateDist_le L _ z hr
      intro a
      have hn : ‖p.2 a‖ < δ / s := by
        simpa only [D, Metric.mem_ball, dist_zero_right] using hpV a
      have hn' : |p.2 a u| < δ / s :=
        (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (p.2 a) u :
          |p.2 a u| ≤ ‖p.2 a‖).trans_lt hn
      have hLift : |s * p.2 a u| ≤ δ := by
        rw [abs_mul, abs_of_pos hs, mul_comm]
        exact ((lt_div_iff₀ hs).mp hn').le
      have hQ : dist ((s * p.2 a u : ℝ) : AddCircle L.val) 0 ≤ δ := by
        exact (by simpa only [AddCircle.coe_zero, sub_zero] using circleDist_project_le L (s * p.2 a u) 0 :
          dist ((s * p.2 a u : ℝ) : AddCircle L.val) 0 ≤ |s * p.2 a u|).trans hLift
      have hx := dist_le_of_mem_confinedRootRectangle L z hpU a
      let d : AddCircle L.val := (s * p.2 a u : ℝ)
      change dist (p.1 a + d) (z a) ≤ r / 6
      have hShift : dist (p.1 a + d) (p.1 a) = dist d 0 := by
        rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right]
      exact (dist_triangle (p.1 a + d) (p.1 a) (z a)).trans
        (by rw [hShift]; dsimp only [d, δ] at hQ hx; linarith)
    change F p ∈ A
    constructor
    · rintro _ ⟨u, rfl⟩ i
      change torusDistance L (loopBranchPath (b.withParticles 1) t (F p).1 (F p).2.1 u i) z < r
      rw [zeroWindingCycleSample_branch1_path b ht.le Nat.one_pos p u i]
      exact hPos _
    · rintro _ ⟨u, rfl⟩ i
      change torusDistance L (loopBranchPath (b.withParticles 1) t (F p).1 (F p).2.2 u i) z < r
      have hBranch := zeroWindingCycleSample_branch2_path b ht.le Nat.one_pos p hp u i
      rw [finRotate_one] at hBranch
      change loopBranchPath (b.withParticles 1) t (F p).1 (F p).2.2 u i = _ at hBranch
      rw [hBranch]
      exact hPos _
  have hA : MeasurableSet A := measurableSet_confinedSingletonEvent b t r z
  have hmF : Measurable F := measurable_zeroWindingCycleSample b t Nat.one_pos
  have hLaw : μ (F ⁻¹' A) = zeroWindingCycleLaw b t Nat.one_pos A :=
    (Measure.map_apply hmF hA).symm
  have hvol : (uniformInsertedRoot L) U = (ENNReal.ofReal b.volume)⁻¹ * ENNReal.ofReal δ ^ 3 := by
    rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, volume_confinedRootRectangle L z hL]
    rfl
  have hV : OAI.HardSphere.Bridge.law V = (bridgeLaw D) ^ 3 := by
    change (Measure.pi fun _ : Fin 3 ↦ bridgeLaw) (univ.pi fun _ ↦ D) = _
    rw [Measure.pi_pi]
    simp
  have hProd : μ (U ×ˢ V) = (ENNReal.ofReal b.volume)⁻¹ * ENNReal.ofReal δ ^ 3 * (bridgeLaw D) ^ 3 := by
    change ((uniformInsertedRoot L).prod OAI.HardSphere.Bridge.law) (U ×ˢ V) = _
    rw [Measure.prod_prod, hvol, hV]
  rw [hLaw, hProd] at hMass
  have hWeight :=
    (zeroWindingCycleLaw_le_freePermutationLoopMeasure b ht (k := 1) Nat.one_pos) A
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul b.volume_pos.le, finRotate_one] at hWeight
  refine le_trans ?_ hWeight
  calc
    _ = (ENNReal.ofReal b.volume * H) *
        ((ENNReal.ofReal b.volume)⁻¹ * ENNReal.ofReal δ ^ 3 * (bridgeLaw D) ^ 3) := by
      have hCancel := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr b.volume_pos).ne' ENNReal.ofReal_ne_top
      rw [show (ENNReal.ofReal b.volume * H) *
          ((ENNReal.ofReal b.volume)⁻¹ * ENNReal.ofReal δ ^ 3 * (bridgeLaw D) ^ 3) =
          (ENNReal.ofReal b.volume * (ENNReal.ofReal b.volume)⁻¹) *
            (H * ENNReal.ofReal δ ^ 3 * (bridgeLaw D) ^ 3) by ac_rfl, hCancel, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass zero_le

end
end BoseEinstein
