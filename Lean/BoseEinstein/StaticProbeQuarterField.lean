import BoseEinstein.SparseFieldRepulsivePressureBarrier
import BoseEinstein.StaticProbePerturbationSlope

/-! The discontinuities of the physical quarter-cell indicator are null. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.PeriodicCutoff
open scoped Topology

noncomputable section

private theorem volume_addCircle_sphere_eq_zero (L : SideLength) (c : AddCircle L.val) (R : ℝ) :
    volume (Metric.sphere c R) = 0 := by
  have hSub : Metric.sphere c R ⊆ {c + (R : AddCircle L.val), c + ((-R : ℝ) : AddCircle L.val)} := by
    intro x hx
    have hDist : dist x c = R := Metric.mem_sphere.mp hx
    obtain ⟨q, hq, _, hNorm⟩ := centered_representative L.val (x - c)
    have hAbs : |q| = R := by rw [← hNorm, ← dist_eq_norm, hDist]
    have hX : x = c + (q : AddCircle L.val) := by rw [hq]; abel
    by_cases hq₀ : 0 ≤ q
    · rw [abs_of_nonneg hq₀] at hAbs
      rw [hX, hAbs]
      exact mem_insert _ _
    · rw [abs_of_neg (lt_of_not_ge hq₀)] at hAbs
      have hq' : q = -R := by linarith
      rw [hX, hq']
      exact mem_insert_of_mem _ (mem_singleton _)
  have hSingle (y : AddCircle L.val) : volume ({y} : Set (AddCircle L.val)) = 0 := by
    rw [← Metric.closedBall_zero (x := y), AddCircle.volume_closedBall]
    simp only [mul_zero, min_eq_right L.property.le, ENNReal.ofReal_zero]
  exact measure_mono_null hSub (measure_union_null (hSingle _) (hSingle _))

private theorem continuousAt_indicator_box_union_of_ne {ι : Type*} (L : SideLength) (S : Finset ι)
    (c : ι → Torus L) (R : ℝ) (x : Torus L) (h : ∀ i ∈ S, ∀ j, dist (x j) (c i j) ≠ R)
    (s : ℝ) : ContinuousAt ((⋃ i ∈ S, box L.val R (c i)).indicator (fun _ ↦ s)) x := by
  let U (i : ι) := box L.val R (c i)
  let D := ⋃ i ∈ S, U i
  have hClosed (i : ι) : IsClosed (U i) := isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall
  have hEvt (i : S) : ∀ᶠ y in 𝓝 x, y ∈ U i.val ↔ x ∈ U i.val := by
    by_cases hx : x ∈ U i.val
    · let V : Set (Torus L) := univ.pi fun j ↦ Metric.ball (c i.val j) R
      have hOpen : IsOpen V := isOpen_set_pi finite_univ (fun _ _ ↦ Metric.isOpen_ball)
      have hxV : x ∈ V := mem_univ_pi.mpr (fun j ↦ Metric.mem_ball.mpr
        (lt_of_le_of_ne (Metric.mem_closedBall.mp (mem_univ_pi.mp hx j)) (h i.val i.property j)))
      have hV : ∀ᶠ y in 𝓝 x, y ∈ V := hOpen.mem_nhds hxV
      exact hV.mono (fun y hy ↦ iff_of_true
        (mem_univ_pi.mpr (fun j ↦ Metric.mem_closedBall.mpr (Metric.mem_ball.mp (mem_univ_pi.mp hy j)).le)) hx)
    · have hV : ∀ᶠ y in 𝓝 x, y ∉ U i.val := (hClosed i.val).isOpen_compl.mem_nhds hx
      exact hV.mono (fun _ hy ↦ iff_of_false hy hx)
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i : S, y ∈ U i.val ↔ x ∈ U i.val := eventually_all.mpr hEvt
  have hSame : D.indicator (fun _ ↦ s) =ᶠ[𝓝 x] fun _ ↦ D.indicator (fun _ ↦ s) x := by
    filter_upwards [hAll] with y hy
    have hEq : y ∈ D ↔ x ∈ D := by
      simp only [D, mem_iUnion]
      exact ⟨fun ⟨i, hi, hyi⟩ ↦ ⟨i, hi, (hy ⟨i, hi⟩).mp hyi⟩,
        fun ⟨i, hi, hxi⟩ ↦ ⟨i, hi, (hy ⟨i, hi⟩).mpr hxi⟩⟩
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem (hEq.mpr hx), indicator_of_mem hx]
    · simp only [indicator_of_notMem (mt hEq.mp hx), indicator_of_notMem hx]
  exact tendsto_const_nhds.congr' hSame.symm

set_option maxHeartbeats 850000 in
/-- Finite unions of torus probe cubes have an almost everywhere continuous
indicator, including the physical quarter-cell union. -/
theorem ae_continuousAt_coldProbeHalfRegionIndicator {ι : Type*} (L : SideLength) (S : Finset ι)
    (c : ι → Torus L) (R s : ℝ) :
    ∀ᵐ x : Torus L ∂volume, ContinuousAt ((coldProbeHalfRegion L S c R).indicator (fun _ ↦ s)) x := by
  have hAE : ∀ᵐ x : Torus L ∂volume, ∀ i : S, ∀ j, dist (x j) (c i.val j) ≠ R / 2 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    have h1 : ∀ᵐ y : AddCircle L.val ∂volume, dist y (c i.val j) ≠ R / 2 := by
      rw [ae_iff]
      have hEq : {y : AddCircle L.val | ¬dist y (c i.val j) ≠ R / 2} = Metric.sphere (c i.val j) (R / 2) := by
        ext y
        simp only [mem_ofPred_eq, not_not, Metric.mem_sphere]
      rw [hEq]
      exact volume_addCircle_sphere_eq_zero L (c i.val j) (R / 2)
    have hEval : Measure.QuasiMeasurePreserving (fun x : Torus L ↦ x j) volume volume :=
      Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val))) j
    exact hEval.ae h1
  exact hAE.mono fun x hx ↦ continuousAt_indicator_box_union_of_ne L S c (R / 2) x
    (fun i hi j ↦ hx ⟨i, hi⟩ j) s

end
end BoseEinstein
