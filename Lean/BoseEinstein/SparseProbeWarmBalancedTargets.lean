import BoseEinstein.SparseProbeWarmPhysicalGain
import BoseEinstein.SparseProbeWarmHardSphereBalancedBathError

/-! The surviving proposal and the bath budget use the same disjoint
balanced quarter targets and their exact physical volume. -/

namespace BoseEinstein

open Set MeasureTheory GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

/-- Pairwise separation of the physical mesh indices makes the balanced
quarter targets disjoint as half-open regions of the torus. -/
theorem sparseProbeWarm_balancedTarget_disjoint {I Q : Type*} (L : SideLength) {n : ℕ}
    (hn : 0 < n) (sites : I → Q ↪ Child n)
    (hSites : Function.Injective (fun p : I × Q ↦ sites p.1 p.2)) :
    Pairwise (fun i i' ↦ Disjoint (⋃ j, torusTrimmedMeshCell L (sites i j) (3 / 8))
      (⋃ j, torusTrimmedMeshCell L (sites i' j) (3 / 8))) := by
  intro i i' hii'
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨j, hx⟩ := mem_iUnion.mp hx
  obtain ⟨j', hy⟩ := mem_iUnion.mp hy
  have hne : sites i j ≠ sites i' j' := fun h ↦ hii' (congrArg Prod.fst (hSites (a₁ := (i, j)) (a₂ := (i', j')) h))
  exact Set.disjoint_left.mp (pairwise_disjoint_torusTrimmedMeshCell L hn (by norm_num : (0 : ℝ) ≤ 3 / 8) hne) hx hy

/-- The physical balanced proposal volume equals the number of probes
in one coarse cell times the common quarter-cube volume. -/
theorem sparseProbeWarm_balancedTarget_volume {Q : Type*} [Fintype Q] (L : SideLength) {n : ℕ}
    (hn : 0 < n) (sites : Q ↪ Child n) :
    (volume : Measure (Torus L)).real (⋃ j, torusTrimmedMeshCell L (sites j) (3 / 8)) =
      (Fintype.card Q : ℝ) * (torusMeshWidth L n / 4) ^ 3 := by
  classical
  let D (j : Q) := torusTrimmedMeshCell L (sites j) (3 / 8)
  have hd : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := fun i j h ↦
    pairwise_disjoint_torusTrimmedMeshCell L hn (by norm_num : (0 : ℝ) ≤ 3 / 8) (sites.injective.ne h)
  have hm (j : Q) : MeasurableSet (D j) := measurableSet_torusTrimmedMeshCell L _ _
  have hCell (j : Q) : (volume : Measure (Torus L)) (D j) = ENNReal.ofReal ((torusMeshWidth L n / 4) ^ 3) := by
    rw [show D j = _ from rfl, volume_torusTrimmedMeshCell L hn _ (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num)]
    congr 2
    ring
  have hV : 0 ≤ (torusMeshWidth L n / 4) ^ 3 := by
    unfold torusMeshWidth
    exact pow_nonneg (div_nonneg (div_nonneg L.property.le (Nat.cast_nonneg _)) (by norm_num)) _
  change ((volume : Measure (Torus L)) (⋃ j, D j)).toReal = _
  rw [measure_iUnion hd hm, tsum_fintype]
  simp only [hCell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hV]

/-- The grouped root proposals cover exactly the ordinary half-open
quarter-probe region on the full list of sites. -/
theorem sparseProbeWarm_balancedTarget_eq_quarterRegion {I Q : Type*} (L : SideLength) {n : ℕ}
    (sites : I → Q ↪ Child n) (S : Finset (Child n))
    (hSites : ∀ j, j ∈ S ↔ ∃ i q, sites i q = j) :
    (⋃ i, ⋃ q, torusTrimmedMeshCell L (sites i q) (3 / 8)) = sparseProbeRegion L S (1 / 4) := by
  ext x
  simp only [mem_iUnion, mem_sparseProbeRegion_iff, hSites, sparseProbeCell,
    show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num]
  constructor
  · rintro ⟨i, q, hq⟩
    exact ⟨sites i q, ⟨i, q, rfl⟩, hq⟩
  · rintro ⟨j, ⟨i, q, rfl⟩, hx⟩
    exact ⟨i, q, hx⟩

/-- The total balanced probe volume is the sum of the volumes of the
unions in each coarse cube. -/
theorem sparseProbeWarm_balancedTarget_totalVolume {I Q : Type*} [Fintype I] [Fintype Q]
    (L : SideLength) {n : ℕ} (hn : 0 < n) (sites : I → Q ↪ Child n)
    (hSites : Function.Injective (fun p : I × Q ↦ sites p.1 p.2)) :
    (volume : Measure (Torus L)).real (⋃ i, ⋃ q, torusTrimmedMeshCell L (sites i q) (3 / 8)) =
      (Fintype.card I : ℝ) * ((Fintype.card Q : ℝ) * (torusMeshWidth L n / 4) ^ 3) := by
  let D (i : I) := ⋃ q, torusTrimmedMeshCell L (sites i q) (3 / 8)
  have hD (i : I) : MeasurableSet (D i) := MeasurableSet.iUnion fun _ ↦ measurableSet_torusTrimmedMeshCell _ _ _
  change ((volume : Measure (Torus L)) (⋃ i, D i)).toReal = _
  rw [measure_iUnion (sparseProbeWarm_balancedTarget_disjoint L hn sites hSites) hD, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
  have hV (i : I) : ((volume : Measure (Torus L)) (D i)).toReal =
      (Fintype.card Q : ℝ) * (torusMeshWidth L n / 4) ^ 3 := sparseProbeWarm_balancedTarget_volume L hn (sites i)
  change (∑ i, ((volume : Measure (Torus L)) (D i)).toReal) = _
  simp only [hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end BoseEinstein
