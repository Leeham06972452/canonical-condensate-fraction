import BoseEinstein.CanonicalCloseChainMesh
import BoseEinstein.SingletonMeshOscillation
import OAI.Analysis.HardSphere.Bridges.MeshLegHit

/-!
# Passing from close chains on the mesh to close chains on the full half-period
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

theorem canonicalHardSphereHalfPathMeasure_ae_staysAllowed (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) :
    ∀ᵐ ω ∂canonicalHalfPathMeasure b (.hardSphere a) T, ω ∈ staysAllowed b.particles b.side a.val := by
  let t := T.val⁻¹ / 2
  let v := Interaction.hardSphere a
  have hD : Measurable (canonicalHalfPathDensity b v T) :=
    ((measurable_interactionPathWeight b v t).mul
      ((measurable_symmetrizedHeatKernel b v t).ennreal_ofReal.comp (measurable_pathEndpoints b))).const_mul _
  rw [canonicalHalfPathMeasure_eq_withDensity]
  apply (ae_withDensity_iff hD).mpr
  refine Eventually.of_forall (fun ω hω ↦ ?_)
  by_contra h
  have hWeight : interactionPathWeight b v t ω = 0 := by
    change (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0
    exact Set.indicator_of_notMem h _
  apply hω
  change (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (interactionPathWeight b v t ω * ENNReal.ofReal (symmetrizedHeatKernel b v t (pathEndpoints b ω))) = 0
  rw [hWeight, zero_mul, mul_zero]

private theorem torusDistance_chainPoint_le (L : SideLength) (z : Torus L) {a R r₀ : ℝ} {n : ℕ}
    (hAR : 0 ≤ a + R) (X : Fin (n + 1) → Torus L)
    (hChain : (X 0, fun i ↦ X i.succ) ∈ torusCloseChainRegion L z a R r₀ n) (i : Fin (n + 1)) :
    torusDistance L z (X i) ≤ r₀ + n * (a + R) := by
  have hCons (j : Fin (n + 1)) : Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus L) (X 0)
      (fun i ↦ X i.succ) j = X j := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]
  have hStep (j : Fin n) : torusDistance L (X j.castSucc) (X j.succ) ≤ a + R := by
    have h := (hChain.2.1 j).2
    change torusDistance L
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus L) (X 0) (fun i ↦ X i.succ) j.castSucc) (X j.succ) ≤ a + R at h
    rwa [hCons] at h
  have hPrefix (j : Fin (n + 1)) : torusDistance L z (X j) ≤ r₀ + (j.val : ℝ) * (a + R) := by
    induction j using Fin.induction with
    | zero => simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] using hChain.1
    | succ j hj =>
      have h := (torusDistance_triangle L z (X j.castSucc) (X j.succ)).trans (add_le_add hj (hStep j))
      simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using h
  exact (hPrefix i).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hAR) r₀)

/-- There is a close chain at some time during the half-period. -/
def canonicalCloseChainDuring (b : Box) (z : Torus b.side) (a R r₀ : ℝ) (n : ℕ) :
    Set (ConfigurationPath b.particles b.side) := ⋃ u : Time, canonicalCloseChainAt b z a R r₀ n u

/-- A path visiting the ball around the chain has a large mesh increment. -/
def canonicalLocalMeshOscillation (b : Box) (z : Torus b.side) (R δ : ℝ) (m : ℕ) :
    Set (ConfigurationPath b.particles b.side) :=
  ⋃ e : Fin 1 ↪ Fin b.particles, restrictConfigurationPath b e ⁻¹'
    ({ω | pathVisitsBall b.side R z 0 ω} ∩ singletonMeshOscillation b.side m δ)

set_option maxHeartbeats 1400000 in
private theorem mem_closeChainMesh_or_oscillation (b : Box) (z : Torus b.side)
    {a R r₀ δ : ℝ} {n m : ℕ} (hm : 0 < m) (hAR : 0 ≤ a + R)
    {ω : ConfigurationPath b.particles b.side} (hAllowed : ω ∈ staysAllowed b.particles b.side a)
    (hChain : ω ∈ canonicalCloseChainDuring b z a R r₀ n) :
    ω ∈ (⋃ j : Fin m, canonicalCloseChainAt b z a (R + 2 * n * δ) (r₀ + δ) n (meshTime j 0)) ∪
      canonicalLocalMeshOscillation b z (r₀ + n * (a + R)) δ m := by
  by_cases hBad : ω ∈ canonicalLocalMeshOscillation b z (r₀ + n * (a + R)) δ m
  · exact Or.inr hBad
  apply Or.inl
  obtain ⟨u, hu⟩ := mem_iUnion.mp hChain
  obtain ⟨j, s, hs⟩ := OAI.HardSphere.Bridge.mesh_covers hm u
  obtain ⟨e, he⟩ := mem_iUnion.mp hu
  let X (v : Time) (i : Fin (n + 1)) := ω v (e i)
  let P (v : Time) : Torus b.side × (Fin n → Torus b.side) := (X v 0, fun i ↦ X v i.succ)
  have h : P u ∈ torusCloseChainRegion b.side z a R r₀ n := he
  have hMove (i : Fin (n + 1)) : torusDistance b.side (X u i) (X (meshTime j 0) i) ≤ δ := by
    let f : Fin 1 ↪ Fin b.particles := ⟨fun _ ↦ e i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let η := restrictConfigurationPath b f ω
    have hVisit : pathVisitsBall b.side (r₀ + n * (a + R)) z 0 η := by
      refine ⟨u, ?_⟩
      have hReach := torusDistance_chainPoint_le b.side z hAR (X u) h i
      change OAI.HardSphere.torusDistance b.side (X u i) z ≤ _
      rw [OAI.HardSphere.torusDistance_comm]
      exact hReach
    have hDiameter : intervalDiameter 0 1 (meshSegment j η) ≤ δ := by
      apply le_of_not_gt
      intro hLarge
      apply hBad
      exact mem_iUnion.mpr ⟨f, ⟨hVisit, ⟨j, hLarge⟩⟩⟩
    have hd := (intervalDistance_le (a := (0 : Time)) (b := (1 : Time)) (s := s) (q := (0 : Time))
      (meshSegment j η)).trans hDiameter
    have hd' : OAI.HardSphere.torusDistance b.side (X (meshTime j (intervalTime 0 1 s)) i)
        (X (meshTime j 0) i) ≤ δ := by
      rw [intervalTime_zero] at hd
      exact hd
    have hs' : intervalTime 0 1 s = s := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * 0 + (s : ℝ) * 1 = (s : ℝ)
      ring
    rw [hs', hs] at hd'
    exact hd'
  have hEdge (i : Fin n) :
      a ≤ torusDistance b.side
        (openChainStep (P (meshTime j 0)).1 (P (meshTime j 0)).2 i).1
        (openChainStep (P (meshTime j 0)).1 (P (meshTime j 0)).2 i).2 := by
    have hCons (l : Fin (n + 1)) : Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus b.side) (X (meshTime j 0) 0)
        (fun i ↦ X (meshTime j 0) i.succ) l = X (meshTime j 0) l := by
      refine Fin.cases ?_ (fun k ↦ ?_) l
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ]
    change a ≤ torusDistance b.side
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus b.side) (X (meshTime j 0) 0)
        (fun i ↦ X (meshTime j 0) i.succ) i.castSucc) (X (meshTime j 0) i.succ)
    rw [hCons]
    have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hNe : e i.castSucc ≠ e i.succ := fun he ↦ hi.ne (e.injective he)
    have hA : ω (meshTime j 0) ∈ allowed b.particles b.side a := hAllowed (mem_range_self _)
    change a ≤ OAI.HardSphere.torusDistance b.side (ω (meshTime j 0) (e i.castSucc)) (ω (meshTime j 0) (e i.succ))
    rcases lt_or_gt_of_ne hNe with hh | hh
    · exact (hA _ _ hh).le
    · rw [OAI.HardSphere.torusDistance_comm]
      exact (hA _ _ hh).le
  refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨e, ?_⟩⟩
  exact mem_torusCloseChainRegion_of_displacement b.side z h (hMove 0) (fun i ↦ hMove i.succ) hEdge

set_option maxHeartbeats 800000 in
/-- A continuous-time chain is detected at the mesh with relaxed radii
unless a path visiting the chain neighborhood has a large mesh increment. -/
theorem measure_canonicalCloseChainDuring_le_mesh_add_oscillation (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (z : Torus b.side) {R r₀ δ : ℝ}
    (hAR : 0 ≤ a.val + R) {n m : ℕ} (hm : 0 < m) :
    let μ := canonicalHalfPathMeasure b (.hardSphere a) T
    μ (canonicalCloseChainDuring b z a.val R r₀ n) ≤
      μ (⋃ j : Fin m, canonicalCloseChainAt b z a.val (R + 2 * n * δ) (r₀ + δ) n (meshTime j 0)) +
      μ (canonicalLocalMeshOscillation b z (r₀ + n * (a.val + R)) δ m) := by
  intro μ
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [canonicalHardSphereHalfPathMeasure_ae_staysAllowed b a T] with ω hAllowed hChain
  exact mem_closeChainMesh_or_oscillation b z hm hAR hAllowed hChain

end
end BoseEinstein
