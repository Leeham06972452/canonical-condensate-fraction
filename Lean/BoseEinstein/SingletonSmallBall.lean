import BoseEinstein.SingletonMeshTailLimit
import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-!
# Uniform small-ball hitting bounds for a free singleton path
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

private theorem measure_freeSingletonPathLaw_positionBall_le (L : SideLength) (t : ℝ) (u : Time)
    (z : Torus L) {R : ℝ} (hR : 0 ≤ R) :
    freePathLaw 1 L t {ω | torusDistance L (ω u 0) z ≤ R} ≤ ENNReal.ofReal (4 * Real.pi * R ^ 3) := by
  let E := {x : Torus L | torusDistance L z x ≤ R}
  have hE : MeasurableSet E := measurableSet_le (measurable_torusDistance_at L z) measurable_const
  have hP := (measurePreserving_singletonConfiguration_apply ⟨1, L⟩).comp (freePathLaw_marginal 1 L t u)
  have hComm (ω : ConfigurationPath 1 L) : torusDistance L (ω u 0) z = torusDistance L z (ω u 0) :=
    OAI.HardSphere.torusDistance_comm L _ _
  have hEq : {ω : ConfigurationPath 1 L | torusDistance L (ω u 0) z ≤ R} =
      (fun ω : ConfigurationPath 1 L ↦ ω u 0) ⁻¹' E := by
    ext ω
    exact (congrArg (· ≤ R) (hComm ω)).to_iff
  have hMass : freePathLaw 1 L t ((fun ω : ConfigurationPath 1 L ↦ ω u 0) ⁻¹' E) =
      (volume : Measure (Torus L)) E := hP.measure_preimage hE.nullMeasurableSet
  rw [hEq, hMass]
  have hShell : E = {x : Torus L | 0 ≤ torusDistance L z x ∧ torusDistance L z x ≤ R} := by
    ext x
    exact ⟨fun hx ↦ ⟨Real.sqrt_nonneg _, hx⟩, And.right⟩
  rw [hShell]
  refine (volume_torusShell_le L z (a := 0) (R := R) le_rfl hR).trans_eq ?_
  rw [sub_zero, show 4 * Real.pi * R ^ 2 * R = 4 * Real.pi * R ^ 3 by ring]

set_option maxHeartbeats 1050000 in
private theorem measure_freeSingletonPathLaw_visitBall_le_mesh (L : SideLength) (t : ℝ)
    (z : Torus L) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) {m : ℕ} (hm : 0 < m) :
    freePathLaw 1 L t {ω | pathVisitsBall L R z 0 ω} ≤
      (m : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (R + δ) ^ 3) +
        freePathLaw 1 L t ({ω | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L m δ) := by
  let μ := freePathLaw 1 L t
  let A (j : Fin m) := {ω : ConfigurationPath 1 L | torusDistance L (ω (meshTime j 0) 0) z ≤ R + δ}
  let B := {ω : ConfigurationPath 1 L | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L m δ
  have hSub : {ω : ConfigurationPath 1 L | pathVisitsBall L R z 0 ω} ⊆ (⋃ j, A j) ∪ B := by
    intro ω hω
    by_cases hBad : ω ∈ singletonMeshOscillation L m δ
    · exact Or.inr ⟨hω, hBad⟩
    apply Or.inl
    obtain ⟨u, hu⟩ := hω
    obtain ⟨j, s, hs⟩ := OAI.HardSphere.Bridge.mesh_covers hm u
    have hd : intervalDiameter 0 1 (meshSegment j ω) ≤ δ :=
      le_of_not_gt (fun hlarge ↦ hBad ⟨j, hlarge⟩)
    have h := (intervalDistance_le (a := (0 : Time)) (b := (1 : Time)) (s := (0 : Time)) (q := s)
      (meshSegment j ω)).trans hd
    rw [intervalTime_zero] at h
    have hs' : intervalTime 0 1 s = s := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * 0 + (s : ℝ) * 1 = (s : ℝ)
      ring
    rw [hs'] at h
    change OAI.HardSphere.torusDistance L (ω (meshTime j 0) 0) (ω (meshTime j s) 0) ≤ δ at h
    rw [hs] at h
    refine mem_iUnion.mpr ⟨j, ?_⟩
    have hTri := OAI.HardSphere.torusDistance_triangle' L (ω (meshTime j 0) 0) (ω u 0) z
    exact hTri.trans (by linarith [hu])
  calc
    _ ≤ μ ((⋃ j, A j) ∪ B) := measure_mono hSub
    _ ≤ μ (⋃ j, A j) + μ B := measure_union_le _ _
    _ ≤ (∑ j, μ (A j)) + μ B := add_le_add (measure_iUnion_fintype_le μ A) le_rfl
    _ ≤ (∑ _ : Fin m, ENNReal.ofReal (4 * Real.pi * (R + δ) ^ 3)) + μ B := by
      apply add_le_add _ le_rfl
      exact Finset.sum_le_sum (fun j _ ↦
        measure_freeSingletonPathLaw_positionBall_le L t (meshTime j 0) z (add_nonneg hR hδ))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

set_option maxHeartbeats 1150000 in
/-- Visits to balls of radius the inverse square of the mesh parameter
have vanishing free mass, uniformly in the torus and the center. -/
theorem eventually_uniform_freeSingletonPathLaw_visitSmallBall {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : SideLength) (z : Torus L),
      (freePathLaw 1 L t).real {ω | pathVisitsBall L (1 / (n + 1 : ℝ) ^ 2) z 0 ω} < ε := by
  have hDecay : Tendsto (fun n : ℕ ↦ 32 * Real.pi / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (32 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  have hOsc := eventually_uniform_freeSingletonPathLaw_localMeshOscillation_small (d := 1) (D := 1) ht
    zero_lt_one zero_le_one (half_pos hε)
  filter_upwards [(tendsto_order.1 hDecay).2 (ε / 2) (half_pos hε), hOsc] with n hn ho
  intro L z
  let μ := freePathLaw 1 L t
  let _ : IsFiniteMeasure μ := by unfold μ freePathLaw; infer_instance
  let N := (n + 1 : ℝ)
  let R := 1 / N ^ 2
  let m := (n + 1) ^ 5
  let B := {ω : ConfigurationPath 1 L | pathVisitsBall L R z 0 ω} ∩ singletonMeshOscillation L m R
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hR : 0 ≤ R := by positivity
  have hRN : R ≤ 1 * N := by
    rw [one_mul]
    exact (div_le_one (pow_pos hN₀ _)).2 (one_le_pow₀ hN) |>.trans hN
  have hErr : μ.real B < ε / 2 := ho L z hR hRN le_rfl
  have h := measure_freeSingletonPathLaw_visitBall_le_mesh L t z hR hR (pow_pos (Nat.succ_pos n) 5)
  have hM : (m : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (R + R) ^ 3) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) ENNReal.ofReal_ne_top
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hM, measure_ne_top μ B⟩) h
  rw [ENNReal.toReal_add hM (measure_ne_top μ B), ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hReal
  have hEq : (m : ℝ) * (4 * Real.pi * (R + R) ^ 3) = 32 * Real.pi / N := by
    rw [show (m : ℝ) = N ^ 5 by simp only [m, N, Nat.cast_pow, Nat.cast_add, Nat.cast_one]]
    dsimp only [R]
    field_simp [hN₀.ne']
    ring
  have hn' : 32 * Real.pi / N < ε / 2 := by simpa only [N, Nat.cast_add, Nat.cast_one] using hn
  rw [hEq] at hReal
  change μ.real _ ≤ 32 * Real.pi / N + μ.real B at hReal
  exact hReal.trans_lt (by linarith)

end
end BoseEinstein
