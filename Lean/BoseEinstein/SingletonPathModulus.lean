import BoseEinstein.SingletonPathLocalization
import Mathlib.MeasureTheory.Measure.Tight

/-!
# A common modulus for local free paths outside a small exceptional set
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- A singleton path has the specified common modulus in the torus distance. -/
def singletonPathModulus (L : SideLength) (δ : ℝ → ℝ) : Set (ConfigurationPath 1 L) :=
  {ω | ∀ ε > 0, ∀ u v : Time, dist u v < δ ε → torusDistance L (ω u 0) (ω v 0) ≤ ε}

set_option maxHeartbeats 725000 in
theorem isClosed_singletonPathModulus (L : SideLength) (δ : ℝ → ℝ) :
    IsClosed (singletonPathModulus L δ) := by
  let S (ε : ℝ) (u v : Time) := {ω : ConfigurationPath 1 L | torusDistance L (ω u 0) (ω v 0) ≤ ε}
  have hEq : singletonPathModulus L δ =
      ⋂ (ε : ℝ) (_ : 0 < ε) (u : Time) (v : Time) (_ : dist u v < δ ε), S ε u v := by
    ext ω
    simp only [singletonPathModulus, mem_iInter, S, mem_ofPred_eq]
  have hS (ε : ℝ) (u v : Time) : IsClosed (S ε u v) := by
    let D (p : Torus L × Torus L) := torusDistance L p.1 p.2
    have hD : Continuous D := BoseEinstein.continuous_torusDistance L
    have hU : Continuous (fun ω : ConfigurationPath 1 L ↦ ω u 0) :=
      (continuous_apply 0).comp (continuous_eval_const u)
    have hV : Continuous (fun ω : ConfigurationPath 1 L ↦ ω v 0) :=
      (continuous_apply 0).comp (continuous_eval_const v)
    have hPair : Continuous (fun ω : ConfigurationPath 1 L ↦ (ω u 0, ω v 0)) := hU.prodMk hV
    change IsClosed {ω : ConfigurationPath 1 L | D (ω u 0, ω v 0) ≤ ε}
    exact isClosed_le (hD.comp hPair) continuous_const
  rw [hEq]
  exact isClosed_iInter (fun ε ↦ isClosed_iInter (fun _ ↦ isClosed_iInter
    (fun u ↦ isClosed_iInter (fun v ↦ isClosed_iInter (fun _ ↦ hS ε u v)))))

set_option maxHeartbeats 950000 in
private theorem torusDistance_freeSingleton_between_times_le (L : SideLength) (t : ℝ)
    (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) (u v : Time) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ d : Fin 3, dist (w (0, d) u) (w (0, d) v) ≤ B) :
    torusDistance L (freeTrajectory 1 L t w X u 0) (freeTrajectory 1 L t w X v 0) ≤
      (3 * Real.sqrt (2 * t)) * B := by
  let s := Real.sqrt (2 * t)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hDist (d : Fin 3) :
      dist (freeTrajectory 1 L t w X u 0 d) (freeTrajectory 1 L t w X v 0 d) ≤ s * B := by
    change dist (X 0 d + ((s * w (0, d) u : ℝ) : AddCircle L.val))
      (X 0 d + ((s * w (0, d) v : ℝ) : AddCircle L.val)) ≤ s * B
    rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, ← mul_sub]
    calc
      _ ≤ ‖s * (w (0, d) u - w (0, d) v)‖ := QuotientAddGroup.norm_mk_le_norm
      _ = s * dist (w (0, d) u) (w (0, d) v) := by rw [norm_mul, Real.norm_of_nonneg hs, dist_eq_norm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h d) hs
  have hD := FreeVisits.torusDistance_le_three_of_coord L (freeTrajectory 1 L t w X u 0)
    (freeTrajectory 1 L t w X v 0) (mul_nonneg hs hB) hDist
  change OAI.HardSphere.torusDistance L (freeTrajectory 1 L t w X u 0) (freeTrajectory 1 L t w X v 0) ≤ _
  exact hD.trans_eq (mul_assoc 3 s B).symm

set_option maxHeartbeats 1050000 in
private theorem exists_shared_modulus_of_compact_wiener {t : ℝ} (ht : 0 < t)
    {K : Set (CoordinatePaths 1)} (hK : IsCompact K) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧ ∀ (L : SideLength) (w : CoordinatePaths 1),
      w ∈ K → ∀ (X : Configuration ⟨1, L⟩), freeTrajectory 1 L t w X ∈ singletonPathModulus L δ := by
  let A := 3 * Real.sqrt (2 * t)
  have hA : 0 < A := mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
  let G (p : CoordinatePaths 1 × Time) (d : Fin 3) := p.1 (0, d) p.2
  have hG : Continuous G := continuous_pi (fun d ↦
    ((continuous_apply (0, d)).comp continuous_fst).eval continuous_snd)
  have hU := (hK.prod isCompact_univ).uniformContinuousOn_of_continuous hG.continuousOn
  have hData (ε : ℝ) (hε : 0 < ε) :
      ∃ η > 0, ∀ w ∈ K, ∀ u v : Time, dist u v < η →
        ∀ d : Fin 3, dist (w (0, d) u) (w (0, d) v) ≤ ε / A := by
    have h₀ : 0 < ε / A := div_pos hε hA
    obtain ⟨η, hη, hMotion⟩ := Metric.uniformContinuousOn_iff.mp hU (ε / A) h₀
    refine ⟨η, hη, fun w hw u v huv d ↦ ?_⟩
    have hUV : dist (w, u) (w, v) < η := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using huv
    have h := hMotion (x := (w, u)) (y := (w, v)) ⟨hw, mem_univ _⟩ ⟨hw, mem_univ _⟩ hUV
    exact (dist_pi_le_iff h₀.le).mp h.le d
  classical
  let δ (ε : ℝ) := if hε : 0 < ε then Classical.choose (hData ε hε) else 1
  refine ⟨δ, fun ε hε ↦ ?_, fun L w hw X ε hε u v huv ↦ ?_⟩
  · rw [show δ ε = Classical.choose (hData ε hε) by simp [δ, hε]]
    exact (Classical.choose_spec (hData ε hε)).1
  · rw [show δ ε = Classical.choose (hData ε hε) by simp [δ, hε]] at huv
    have h := (Classical.choose_spec (hData ε hε)).2 w hw u v huv
    exact (torusDistance_freeSingleton_between_times_le L t w X u v (div_nonneg hε.le hA.le) h).trans_eq
      (mul_div_cancel₀ _ hA.ne')

set_option maxHeartbeats 1250000 in
/-- For paths visiting a fixed ball, one common modulus captures all
but an arbitrarily small free mass, uniformly in the side and center. -/
theorem exists_singletonPathModulus_localEvent_small {t R ε : ℝ} (ht : 0 < t)
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ η > 0, 0 < δ η) ∧ ∀ (L : SideLength) (z : Torus L),
      (freePathLaw 1 L t).real ({ω | pathVisitsBall L R z 0 ω} ∩ (singletonPathModulus L δ)ᶜ) < ε := by
  obtain ⟨C, hC, hLocal⟩ := exists_freeSingletonPathLaw_localEvent_le_rpow t
  let μ := coordinateWiener 1
  let A := C.toReal * (1 + R) ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let p := ε / (2 * (A + 1))
  have hp : 0 < p := div_pos hε (by positivity)
  have hT : IsTightMeasureSet ({μ} : Set (Measure (CoordinatePaths 1))) :=
    isTightMeasureSet_singleton (μ := μ)
  obtain ⟨K, hK, hMass⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT)
    (ENNReal.ofReal (p ^ 2)) (ENNReal.ofReal_pos.mpr (pow_pos hp _))
  have hKMass := hMass μ (mem_singleton μ)
  obtain ⟨δ, hδ, hMod⟩ := exists_shared_modulus_of_compact_wiener ht hK
  refine ⟨δ, hδ, fun L z ↦ ?_⟩
  let E : Set (ConfigurationPath 1 L) := {ω | pathVisitsBall L R z 0 ω} ∩ (singletonPathModulus L δ)ᶜ
  have hE : MeasurableSet E := (pathVisitsBall_isClosed L R z 0).measurableSet.inter
    (isClosed_singletonPathModulus L δ).measurableSet.compl
  have hKc : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hTest (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) (hX : freeTrajectory 1 L t w X ∈ E) :
      w ∈ Kᶜ ∧ ∃ u : Time, torusDistance L z (freeTrajectory 1 L t w X u 0) ≤ R := by
    refine ⟨fun hw ↦ hX.2 (hMod L w hw X), ?_⟩
    obtain ⟨u, hu⟩ := hX.1
    refine ⟨u, ?_⟩
    change OAI.HardSphere.torusDistance L z (freeTrajectory 1 L t w X u 0) ≤ R
    rwa [OAI.HardSphere.torusDistance_comm]
  have h := (hLocal L z hR hE hKc hTest).trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hKMass (by norm_num : 0 ≤ (1 / 2 : ℝ))))
  have hFin : C * ENNReal.ofReal ((1 + R) ^ 3) * (ENNReal.ofReal (p ^ 2)) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hReal : (freePathLaw 1 L t).real E ≤ A * (p ^ 2) ^ (1 / 2 : ℝ) := by
    simpa only [Measure.real_def, A, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (show 0 ≤ (1 + R) ^ 3 by positivity),
      ENNReal.toReal_ofReal (sq_nonneg p)] using ENNReal.toReal_mono hFin h
  have hp₁ : (p ^ 2) ^ (1 / 2 : ℝ) = p := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos hp]
  rw [hp₁] at hReal
  refine hReal.trans_lt ?_
  change A * (ε / (2 * (A + 1))) < ε
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hA hε.le]

end
end BoseEinstein
