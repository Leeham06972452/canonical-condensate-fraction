import BoseEinstein.WarmHardSphereRetainedFromNativeCaps
import BoseEinstein.WarmQuarterOrderedReferenceCaps
import BoseEinstein.ColdNativeUpperSitePressure

/-! The hard-sphere replant uses the matched native cap and retained supply. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The physical retained lower mean in the maximizing sector on the
represented coarse cubes. The selected layout is the one used for the cap. -/
def WarmRoundedHardSphereRetainedLowerWithCap (W gain arm δ A D clearance : ℝ) (M : ℕ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .bounded _ => False
  | .hardSphere a =>
    ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
      let H := torusMeshWidth full.side n
      4 * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : C ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      SparseProbeQuarterWideDensityCaps full a T S gain μ (6 * H)
        (fun i : C ↦ torusMeshCenter full.side i.val) A →
      ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles),
        let w := sparseProbeQuarterField full.side S gain
        let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
        let b := full.withParticles j
        let η := canonicalStaticFieldTiltedLaw b (.hardSphere a) T w (-1)
        let k := sparseWholePeriodArmIndex a.val (scaledInverseTemperature 1 T) arm
        let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
        let origin (i : C) := sparseProbeWarmCoarseOrigin full.side i.val
        staticFieldMaxSectorRatio full (.hardSphere a) T w (-1) μ =
            staticFieldSectorRatio full (.hardSphere a) T w (-1) μ j ∧
        ENNReal.ofReal (δ / 6 * (C.card : ℝ) * H ^ 3) ≤ ∑ i : C,
          ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b C origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η

/-- The actual separated coarse cap and physical retained lower bound assemble
the native hard-sphere replant input at the same rounded witness and clock. -/
theorem exists_eventually_warmHardSphereRetainedData_of_occupancyAndLowerWithCap
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ mass : ℝ} (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ gain arm δ D clearance : ℝ, ∀ M : ℕ, 0 ≤ gain → gain ≤ 1 →
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M) →
      EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedInput (4 * (base : ℝ)) ζ gain arm δ A D clearance M) := by
  obtain ⟨A, hA, hCap⟩ := exists_eventually_warmQuarterBalancedReferenceCaps_of_occupancy
    (.hardSphere a) ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hMass
  refine ⟨A, hA, ?_⟩
  intro gain arm δ D clearance M hGain hGain₁ hOcc hLower
  have hWide := hCap gain hGain hGain₁ hOcc
  have hK := tendsto_densityDilationHealingLength (.hardSphere a) ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le (.hardSphere a) ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  unfold EventuallyColdRoundedWitnesses at hLower ⊢
  filter_upwards [hWide, hLower] with nominal hnWide hnLower
  filter_upwards [hnWide, hnLower, hPart, hK.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiWide hiLower hiPart hiScale
  filter_upwards [hiWide, hiLower, hiPart] with box hbWide hbLower hbPart
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨w.scatteringLength, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hn : 0 < n := pow_pos hBase _
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH : torusMeshWidth b.side n = mesh.coarseSide := by
    change b.side.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  have hHlo : 4 * K ≤ torusMeshWidth b.side n := hH.symm ▸ mesh.coarseSide_mem.1
  have hHhi : torusMeshWidth b.side n ≤ (4 * (base : ℝ)) * K := by
    rw [hH]
    exact mesh.coarseSide_mem.2.le.trans_eq (by ring)
  have hFine : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a') τ :=
    (hbPart 0 (Nat.zero_le _)).2.1
  obtain ⟨C, hC, fiber, sites, hSites, hHome, hSep, hWide⟩ := hbWide mesh V hV hValid
  have hPhysicalWide : SparseProbeQuarterWideDensityCaps b a' τ S gain μ (6 * torusMeshWidth b.side n)
      (fun i : C ↦ torusMeshCenter b.side i.val) A := hWide
  have hLower' : WarmRoundedHardSphereRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M
      b w τ K μ S := hbLower mesh V hV hValid
  have hLowerHard : WarmRoundedHardSphereRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M
      b (.hardSphere a') τ K μ S := hw ▸ hLower'
  change Nonempty (WarmRoundedHardSphereRetainedData (4 * (base : ℝ)) ζ gain arm δ A D clearance M
    b a' τ K μ S)
  obtain ⟨previous, hPrevious, hActive, hRetained⟩ :=
    hLowerHard C sites hC hHlo hHhi hSites hHome hSep hPhysicalWide
  exact ⟨{
    coarseSize := n
    coarseSize_pos := hn
    fineSize_pos := hm
    coarse := C
    fiber := fiber
    sites := sites
    full_sites := hSites
    home := hHome
    width_lo := hHlo
    width_hi := hHhi
    fine_width := hFine
    growth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
    partition_pos := hZ
    previous := previous
    sector_le := hPrevious
    active := hActive
    wide := hPhysicalWide
    lower := hRetained
  }⟩

end
end BoseEinstein


