import BoseEinstein.SparseProbeBalancedRootOffset
import BoseEinstein.SparseProbeGeometry

/-! The actual trimmed mesh probe cells are translates of the same
trimmed core, so all coarse probes share one offset law. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere
open scoped ENNReal

open private meshCoordinate meshCoordinate_projects torusTrimmedMeshInterval from BoseEinstein.TorusUniformMesh

noncomputable section

/-- The translation from the zero-index mesh cube to the selected cube. -/
def sparseProbeMeshCoreShift (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) : Torus L :=
  localTorusPositionProject L (fun j ↦ torusMeshWidth L m * (i j).val)

/-- Translation respects the exact half-open trimming convention. -/
theorem torusTrimmedMeshCell_eq_sparseProbeShiftedCore (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {w : ℝ} (hw : 0 ≤ w) :
    torusTrimmedMeshCell L i w =
      sparseProbeShiftedCore L (torusTrimmedMeshCell L (fun _ ↦ ⟨0, hm⟩) w) (sparseProbeMeshCoreShift L i) := by
  let r := torusMeshWidth L m
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hL : r * (m : ℝ) = L.val := div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  have hBase (x : ℝ) (hx : x ∈ Ioc 0 L.val) : meshCoordinate L (x : AddCircle L.val) = x := by
    unfold meshCoordinate
    rw [AddCircle.equivIoc_coe_eq (by simpa only [zero_add] using hx)]
  have hOne : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  ext x
  change x ∈ torusTrimmedMeshCell L i w ↔
    x - sparseProbeMeshCoreShift L i ∈ torusTrimmedMeshCell L (fun _ ↦ ⟨0, hm⟩) w
  constructor
  · intro hx
    apply mem_univ_pi.mpr
    intro j
    let a := meshCoordinate L (x j)
    let v := r * ((i j).val : ℝ)
    have hA := mem_univ_pi.mp hx j
    change a ∈ Ioc (r * ((i j).val + w)) (r * ((i j).val + 1 - w)) at hA
    have ha : a - v ∈ Ioc (r * w) (r * (1 - w)) := by
      constructor
      · unfold v; linarith only [hA.1]
      · unfold v; linarith only [hA.2]
    have hJ : a - v ∈ Ioc 0 L.val := by
      refine ⟨lt_of_le_of_lt (mul_nonneg hr.le hw) ha.1, ha.2.trans ?_⟩
      rw [← hL]
      exact mul_le_mul_of_nonneg_left (by linarith only [hOne, hw]) hr.le
    have hp : ((a - v : ℝ) : AddCircle L.val) = (x - sparseProbeMeshCoreShift L i) j := by
      change ((a - v : ℝ) : AddCircle L.val) = x j - (v : AddCircle L.val)
      rw [AddCircle.coe_sub, meshCoordinate_projects]
    change meshCoordinate L ((x - sparseProbeMeshCoreShift L i) j) ∈
      Ioc (r * (((0 : ℕ) : ℝ) + w)) (r * (((0 : ℕ) : ℝ) + 1 - w))
    rw [← hp, hBase _ hJ, Nat.cast_zero, zero_add, zero_add]
    exact ha
  · intro hx
    apply mem_univ_pi.mpr
    intro j
    let a := meshCoordinate L ((x - sparseProbeMeshCoreShift L i) j)
    let v := r * ((i j).val : ℝ)
    have hRaw := mem_univ_pi.mp hx j
    change a ∈ Ioc (r * (((0 : ℕ) : ℝ) + w)) (r * (((0 : ℕ) : ℝ) + 1 - w)) at hRaw
    have hA : a ∈ Ioc (r * w) (r * (1 - w)) := by simpa only [Nat.cast_zero, zero_add] using hRaw
    have ha : a + v ∈ Ioc (r * ((i j).val + w)) (r * ((i j).val + 1 - w)) := by
      constructor
      · unfold v; linarith only [hA.1]
      · unfold v; linarith only [hA.2]
    have hUpper : ((i j).val : ℝ) + 1 ≤ m := by exact_mod_cast (i j).isLt
    have hJ : a + v ∈ Ioc 0 L.val := by
      refine ⟨lt_of_le_of_lt (by positivity) ha.1, ha.2.trans ?_⟩
      rw [← hL]
      exact mul_le_mul_of_nonneg_left (by linarith only [hUpper, hw]) hr.le
    have hp : ((a + v : ℝ) : AddCircle L.val) = x j := by
      rw [AddCircle.coe_add, meshCoordinate_projects]
      change x j - (v : AddCircle L.val) + (v : AddCircle L.val) = x j
      exact sub_add_cancel _ _
    change meshCoordinate L (x j) ∈ Ioc (r * ((i j).val + w)) (r * ((i j).val + 1 - w))
    rw [← hp, hBase _ hJ]
    exact ha

/-- The common shape-index law pushes forward to the actual union of
the selected trimmed probes in every balanced coarse cell. -/
theorem sparseProbe_lintegral_from_balancedMeshOffsets {Q : Type*} [Fintype Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (L : SideLength) {m : ℕ} (hm : 0 < m)
    (sites : Q ↪ (Fin 3 → Fin m)) {w : ℝ} (hw : 0 ≤ w) {f : Torus L → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in (⋃ i, torusTrimmedMeshCell L (sites i) w), f y =
      ∫⁻ p, f (p.2 + sparseProbeMeshCoreShift L (sites p.1)) ∂(Measure.count : Measure Q).prod
        ((volume : Measure (Torus L)).restrict (torusTrimmedMeshCell L (fun _ ↦ ⟨0, hm⟩) w)) := by
  let D := torusTrimmedMeshCell L (fun _ ↦ ⟨0, hm⟩) w
  let c (i : Q) := sparseProbeMeshCoreShift L (sites i)
  have hD : MeasurableSet D := measurableSet_torusTrimmedMeshCell L _ _
  have hShape (i : Q) : torusTrimmedMeshCell L (sites i) w = sparseProbeShiftedCore L D (c i) :=
    torusTrimmedMeshCell_eq_sparseProbeShiftedCore L hm (sites i) hw
  have hDisj : Pairwise (fun i j ↦ Disjoint (sparseProbeShiftedCore L D (c i)) (sparseProbeShiftedCore L D (c j))) := by
    intro i j h
    rw [← hShape i, ← hShape j]
    exact pairwise_disjoint_torusTrimmedMeshCell L hm hw (sites.injective.ne h)
  simp_rw [hShape]
  exact sparseProbe_lintegral_from_balancedRootOffset L hD c hDisj hf

end
end BoseEinstein
