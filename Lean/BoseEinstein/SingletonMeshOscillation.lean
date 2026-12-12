import BoseEinstein.SingletonPathLocalization
import OAI.Analysis.HardSphere.Cutoffs.DiameterTail

/-!
# Local probability of a large Brownian increment on a time mesh
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

/-- A singleton path has a mesh interval whose diameter exceeds the cutoff. -/
def singletonMeshOscillation (L : SideLength) (m : ℕ) (δ : ℝ) : Set (ConfigurationPath 1 L) :=
  meshEvent m {ω | δ < intervalDiameter 0 1 ω}

theorem measurableSet_singletonMeshOscillation (L : SideLength) (m : ℕ) (δ : ℝ) :
    MeasurableSet (singletonMeshOscillation L m δ) :=
  meshEvent_measurable m (measurableSet_lt measurable_const (intervalDiameter_continuous L 0 1).measurable)

private theorem torusDistance_freeSingleton_eq_zeroStart (L : SideLength) (t : ℝ)
    (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) (u v : Time) :
    OAI.HardSphere.torusDistance L (freeTrajectory 1 L t w X u 0) (freeTrajectory 1 L t w X v 0) =
      OAI.HardSphere.torusDistance L (freeTrajectory 1 L t w 0 u 0) (freeTrajectory 1 L t w 0 v 0) := by
  unfold OAI.HardSphere.torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let x : AddCircle L.val := (Real.sqrt (2 * t) * w (0, j) u : ℝ)
  let y : AddCircle L.val := (Real.sqrt (2 * t) * w (0, j) v : ℝ)
  change dist (X 0 j + x) (X 0 j + y) ^ 2 = dist (0 + x) (0 + y) ^ 2
  rw [dist_add_left, zero_add, zero_add]

private theorem singletonMeshOscillation_freeTrajectory_iff (L : SideLength) (m : ℕ) (t δ : ℝ)
    (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) :
    freeTrajectory 1 L t w X ∈ singletonMeshOscillation L m δ ↔
      freeTrajectory 1 L t w 0 ∈ singletonMeshOscillation L m δ := by
  have he (j : Fin m) :
      diameterMap 0 1 (meshSegment j (freeTrajectory 1 L t w X)) =
        diameterMap 0 1 (meshSegment j (freeTrajectory 1 L t w 0)) := by
    apply ContinuousMap.ext
    intro p
    exact torusDistance_freeSingleton_eq_zeroStart L t w X
      (meshTime j (intervalTime 0 1 p.1)) (meshTime j (intervalTime 0 1 p.2))
  change (∃ j : Fin m, δ < ‖diameterMap 0 1 (meshSegment j (freeTrajectory 1 L t w X))‖) ↔
    ∃ j : Fin m, δ < ‖diameterMap 0 1 (meshSegment j (freeTrajectory 1 L t w 0))‖
  simp only [he]

set_option maxHeartbeats 950000 in
theorem coordinateWiener_singletonMeshOscillation_le (L : SideLength) {t δ r c : ℝ} {M : ℝ≥0∞}
    (htail : ∀ d : ℝ, 0 ≤ d → wiener {w | d ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * d ^ 2)))
    (ht : 0 < t) (hδ : 0 ≤ δ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) (htr : t / m ≤ r ^ 2) :
    coordinateWiener 1 {w | freeTrajectory 1 L t w 0 ∈ singletonMeshOscillation L m δ} ≤
      (m : ℝ≥0∞) * (3 * M * ENNReal.ofReal (Real.exp (-c * ((δ / r) / 36) ^ 2))) := by
  let s := t / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < s := div_pos ht hmR
  let E : Set (ConfigurationPath 1 L) := {ω | δ < intervalDiameter 0 1 ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (intervalDiameter_continuous L 0 1).measurable
  have hStep (X : Configuration ⟨1, L⟩) :
      coordinateWiener 1 {w | freeTrajectory 1 L s w X ∈ E} ≤
        3 * M * ENNReal.ofReal (Real.exp (-c * ((δ / r) / 36) ^ 2)) := by
    have hEq : {w | freeTrajectory 1 L s w X ∈ E} =
        {w | δ / r < diameterRatio r (freeTrajectory 1 L s w X)} := by
      ext w
      change δ < intervalDiameter 0 1 (freeTrajectory 1 L s w X) ↔
        δ / r < intervalDiameter 0 1 (freeTrajectory 1 L s w X) / r
      exact (div_lt_div_iff_of_pos_right hr).symm
    rw [hEq]
    exact free_diameterRatio_tail htail hr htr (div_nonneg hδ hr.le) X
  have htEq : (m : ℝ) * s = t := by
    change (m : ℝ) * (t / (m : ℝ)) = t
    rw [mul_comm, div_mul_cancel₀ _ hmR.ne']
  have h := meshEvent_free_bound m hm hE hs _ hStep (0 : Configuration ⟨1, L⟩)
  rw [htEq] at h
  exact h

set_option maxHeartbeats 950000 in
/-- For paths that visit a fixed ball, a large mesh increment has a
Gaussian upper bound with a cubic factor from the Lebesgue starting volume. -/
theorem exists_freeSingletonPathLaw_localMeshOscillation_le {t : ℝ} (ht : 0 < t) :
    ∃ (C M : ℝ≥0∞) (c : ℝ), C ≠ ∞ ∧ M ≠ ∞ ∧ 0 < c ∧
      ∀ (L : SideLength) (z : Torus L) {R δ r : ℝ}, 0 ≤ R → 0 ≤ δ → 0 < r →
        ∀ m : ℕ, 0 < m → t / m ≤ r ^ 2 →
        freePathLaw 1 L t ({ω | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L m δ) ≤
          C * ENNReal.ofReal ((1 + R) ^ 3) *
            ((m : ℝ≥0∞) * (3 * M * ENNReal.ofReal (Real.exp (-c * ((δ / r) / 36) ^ 2)))) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hLocal⟩ := exists_freeSingletonPathLaw_localEvent_le_rpow t
  obtain ⟨c, M, hc, hM, htail⟩ := wiener_norm_gaussian_tail
  refine ⟨C, M, c, hC, hM.ne, hc, ?_⟩
  intro L z R δ r hR hδ hr m hm htr
  let E : Set (ConfigurationPath 1 L) := {ω | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L m δ
  let S : Set (CoordinatePaths 1) := {w | freeTrajectory 1 L t w 0 ∈ singletonMeshOscillation L m δ}
  have hOsc := measurableSet_singletonMeshOscillation L m δ
  have hE : MeasurableSet E := (pathVisitsBall_isClosed L R z 0).measurableSet.inter hOsc
  have hZero : Continuous (fun w : CoordinatePaths 1 ↦ freeTrajectory 1 L t w 0) :=
    (freeTrajectory_continuous 1 L t).comp (continuous_id.prodMk continuous_const)
  have hS : MeasurableSet S := hOsc.preimage hZero.measurable
  have hTest (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) (hX : freeTrajectory 1 L t w X ∈ E) :
      w ∈ S ∧ ∃ u : Time, torusDistance L z (freeTrajectory 1 L t w X u 0) ≤ R := by
    refine ⟨(singletonMeshOscillation_freeTrajectory_iff L m t δ w X).mp hX.2, ?_⟩
    obtain ⟨u, hu⟩ := hX.1
    refine ⟨u, ?_⟩
    change OAI.HardSphere.torusDistance L z (freeTrajectory 1 L t w X u 0) ≤ R
    rw [OAI.HardSphere.torusDistance_comm]
    exact hu
  refine (hLocal L z hR hE hS hTest).trans (mul_le_mul' le_rfl ?_)
  exact ENNReal.rpow_le_rpow (coordinateWiener_singletonMeshOscillation_le L htail ht hδ hr m hm htr)
    (by norm_num)

end
end BoseEinstein
