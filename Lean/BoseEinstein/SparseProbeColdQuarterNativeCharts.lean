import BoseEinstein.WarmSelectedRoundedWitness
import BoseEinstein.SparseProbeWarmBoundedQuarterRelativeSelection
import BoseEinstein.SparseProbeColdQuarterChargeAssembly

/-! # Coarse sources and native gates for the cold quarter probes -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped Classical ENNReal

open private torusTrimmedMeshInterval torusMeshInterval from BoseEinstein.TorusUniformMesh
open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- An enumeration of the original probe set yields an assignment whose
fibres have exactly the multiplicity of the enumeration. -/
theorem exists_coldQuarterHome_of_sites {I Q : Type*} [Fintype I] [Fintype Q] [Nonempty I]
    {n : ℕ} (sites : I × Q ↪ Child n) :
    ∃ home : Child n → I, (∀ i q, home (sites (i, q)) = i) ∧
      ∀ i, ((Finset.univ.map sites).filter (fun j ↦ home j = i)).card = Fintype.card Q := by
  let S := Finset.univ.map sites
  let home (j : Child n) : I := if h : j ∈ S then (Finset.mem_map.mp h).choose.1
    else Classical.choice inferInstance
  have hHome (i : I) (q : Q) : home (sites (i, q)) = i := by
    have h : sites (i, q) ∈ S := Finset.mem_map_of_mem _ (Finset.mem_univ _)
    dsimp only [home]
    rw [dite_eq_left h]
    exact congrArg Prod.fst (sites.injective (Finset.mem_map.mp h).choose_spec.2)
  refine ⟨home, hHome, fun i ↦ ?_⟩
  let fiber : Q ↪ Child n :=
    ⟨fun q ↦ sites (i, q), fun _ _ h ↦ congrArg Prod.snd (sites.injective h)⟩
  have hFiber : S.filter (fun j ↦ home j = i) = Finset.univ.map fiber := by
    ext j
    constructor
    · intro hj
      obtain ⟨hS, hI⟩ := Finset.mem_filter.mp hj
      obtain ⟨⟨k, q⟩, _, rfl⟩ := Finset.mem_map.mp hS
      rw [hHome] at hI
      subst k
      exact Finset.mem_map_of_mem fiber (Finset.mem_univ q)
    · intro hj
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem sites (Finset.mem_univ _), hHome i q⟩
  rw [hFiber, Finset.card_map, Finset.card_univ]

/-- The coarse source cubes are exact translates of the zero coarse cube.
The shifts lie within one coarse width of the corresponding chart origins. -/
theorem coldQuarterCoarseSource_shiftedCore (L : SideLength) {n : ℕ} (hn : 0 < n) (i : Child n) :
    torusMeshCell L i = sparseProbeShiftedCore L (torusMeshCell L (fun _ ↦ ⟨0, hn⟩))
      (sparseProbeMeshCoreShift L i) ∧
    torusDistance L (localTorusPositionProject L (sparseProbeWarmCoarseOrigin L i))
      (sparseProbeMeshCoreShift L i) ≤ torusMeshWidth L n := by
  have hTrim (j : Child n) : torusTrimmedMeshCell L j 0 = torusMeshCell L j := by
    ext x
    simp only [torusTrimmedMeshCell, torusMeshCell, mem_univ_pi, torusTrimmedMeshInterval, torusMeshInterval,
      add_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · simpa only [hTrim] using torusTrimmedMeshCell_eq_sparseProbeShiftedCore L hn i
      (show 0 ≤ (0 : ℝ) from le_rfl)
  · let H := torusMeshWidth L n
    have hH : 0 ≤ H := div_nonneg L.property.le (Nat.cast_nonneg _)
    have hDist (d : Fin 3) : dist (localTorusPositionProject L (sparseProbeWarmCoarseOrigin L i) d)
        (sparseProbeMeshCoreShift L i d) ≤ H / 2 := by
      unfold sparseProbeWarmCoarseOrigin sparseProbeMeshCoreShift
      refine (circleDist_project_le L _ _).trans ?_
      rw [show H * ((i d).val + 1 / 2 : ℝ) - H * (i d).val = H / 2 by ring,
        abs_of_nonneg (div_nonneg hH (by norm_num))]
    have hSum : (∑ d : Fin 3, dist (localTorusPositionProject L (sparseProbeWarmCoarseOrigin L i) d)
        (sparseProbeMeshCoreShift L i d) ^ 2) ≤ H ^ 2 := by
      refine (Finset.sum_le_sum fun d _ ↦ pow_le_pow_left₀ dist_nonneg (hDist d) 2).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
      nlinarith only [sq_nonneg H]
    simpa only [torusDistance, Real.sqrt_sq hH] using Real.sqrt_le_sqrt hSum

/-- On the real subperiod record the reached roots use the original two
anchor labels, both in the selected coarse chart. -/
theorem coldQuarterAnchor_mem_guard_of_reach (b : Box)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {n : ℕ} (i : Child n) {reach : ℝ} (hReach : reach ≤ torusMeshWidth b.side n)
    {p : SubperiodFrozenMarkSample b (Frozen root)}
    (hp : p ∈ quarterSubperiodAnchorReach b τ σ root reach)
    (hSource : p.1.2 ⟨root, by simp⟩ ∈ torusMeshCell b.side i) (d : Fin 2) :
    staticProbeRootAnchor b τ σ root p.1.1.1.1 d ∈ sparseProbeGuard b.side i :=
  mem_sparseProbeGuard_of_dist_le b.side i hSource ((hp d).trans hReach)

/-- Close neighbors of every reachable anchor lie together in an actual
half-shifted fine cell meeting the same selected coarse family. -/
theorem coldQuarterAnchorFineCover (b : Box) {n fine : ℕ} (hf : 0 < fine)
    (coarse : Finset (Child n)) {reach gap : ℝ}
    (hReach : reach ≤ torusMeshWidth b.side n) (hGap : gap < torusMeshWidth b.side fine / 2)
    (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) (d : Fin 2)
    (root : Fin b.particles)
    (hReached : splitTiltedSubperiodArms b (Frozen root) p ∈ quarterSubperiodAnchorReach b τ σ root reach)
    (hSource : ∃ i ∈ coarse, p.1.1.2 root ∈ torusMeshCell b.side i) :
    let X := sparseProbeSubperiodAnchorCut b d p
    let a := (subperiodCanonicalAssignment τ σ d).symm root
    ∀ k, torusDistance b.side (X a) (X k) ≤ gap →
      ∃ j : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse,
        X a ∈ halfShiftedTorusMeshCell b.side j.val.1 j.val.2 ∧
          X k ∈ halfShiftedTorusMeshCell b.side j.val.1 j.val.2 := by
  intro X a k hk
  obtain ⟨i, hi, hPos⟩ := hSource
  have hGuard : X a ∈ sparseProbeGuard b.side i := by
    exact coldQuarterAnchor_mem_guard_of_reach b τ σ root i hReach hReached hPos d
  obtain ⟨shift, cell, hAnchor, hOther⟩ := exists_halfShiftedTorusMeshCell_of_close b.side hf (hk.trans_lt hGap)
  exact ⟨⟨(shift, cell), i, hi, X a, hAnchor, hGuard⟩, hAnchor, hOther⟩

/-- Membership in the physical gate and its source ensures the bath chart
condition and the Gaussian replant distance for the same quarter targets. -/
theorem coldQuarterAnchor_chart_and_replant (b : Box)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {n m : ℕ} (hn : 0 < n) (i : Child n) (j : Child m) {reach : ℝ}
    (hReach : reach ≤ torusMeshWidth b.side n)
    (hHome : torusTrimmedMeshCell b.side j (3 / 8) ⊆ torusMeshCell b.side i)
    {p : SubperiodFrozenMarkSample b (Frozen root)}
    (hp : p ∈ quarterSubperiodAnchorReach b τ σ root reach)
    (hSource : p.1.2 ⟨root, by simp⟩ ∈ torusMeshCell b.side i) :
    (∀ d k, dist (localTorusPositionProject b.side (sparseProbeWarmCoarseOrigin b.side i) k)
      (staticProbeRootAnchor b τ σ root p.1.1.1.1 d k) ≤ 3 * torusMeshWidth b.side n / 2) ∧
    ∀ x ∈ sparseProbeCell b.side j (1 / 4), ∀ d,
      torusDistance b.side (staticProbeRootAnchor b τ σ root p.1.1.1.1 d) x ≤
        4 * torusMeshWidth b.side n := by
  have hGuard (d : Fin 2) := coldQuarterAnchor_mem_guard_of_reach b τ σ root i hReach hp hSource d
  refine ⟨fun d k ↦ hGuard d k, fun x hx d ↦ ?_⟩
  apply torusDistance_le_four_mul_of_mem_sparseProbeGuard b.side hn i _ (hGuard d)
  apply hHome
  change x ∈ torusTrimmedMeshCell b.side j ((1 - (1 / 4 : ℝ)) / 2) at hx
  rwa [show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num] at hx

end
end BoseEinstein
