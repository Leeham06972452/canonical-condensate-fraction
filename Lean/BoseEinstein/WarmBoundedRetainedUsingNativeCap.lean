import BoseEinstein.WarmBoundedQuarterLongSupplyParameters
import BoseEinstein.WarmQuarterOrderedReferenceCaps
import BoseEinstein.ColdNativeUpperSitePressure

/-! The bounded replant uses the matched native cap and retained supply. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The physical retained lower mean in the maximizing sector on the
represented coarse cubes. The selected layout is the one used for the cap. -/
def WarmRoundedBoundedRetainedLowerWithCap (W gain arm δ A D clearance : ℝ) (M : ℕ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .hardSphere _ => False
  | .bounded a =>
    ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
      let H := torusMeshWidth full.side n
      4 * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : C ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      BoundedQuarterWideDensityCaps full a T S gain μ (6 * H)
        (fun i : C ↦ torusMeshCenter full.side i.val) A →
      ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles),
        let w := sparseProbeQuarterField full.side S gain
        let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
        let b := full.withParticles j
        let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
        let k := sparseWholePeriodArmIndex a.scatteringLength (scaledInverseTemperature 1 T) arm
        let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
        let origin (i : C) := sparseProbeWarmCoarseOrigin full.side i.val
        staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ =
            staticFieldSectorRatio full (.bounded a) T w (-1) μ j ∧
        ENNReal.ofReal (δ * ((C.card : ℝ) * H ^ 3)) ≤ ∑ i : C,
          ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b C origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η

/-- Bounded exact replant data on a rounded witness. -/
def WarmRoundedBoundedRetainedInput (W ζ gain arm δ A D clearance : ℝ) (M : ℕ)
    (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {n : ℕ} (S : Finset (Child n)) : Prop :=
  match v with
  | .hardSphere _ => False
  | .bounded a => Nonempty (WarmRoundedBoundedRetainedData W ζ gain arm δ A D clearance M b a T K μ S)

/-- The actual separated coarse cap and physical retained lower bound assemble
the native bounded replant input at the same rounded witness and clock. -/
theorem exists_eventually_warmBoundedRetainedData_of_occupancyAndLowerWithCap
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ mass : ℝ} (R₀ : ℝ) (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ R₀ ≤ A ∧ ∀ gain arm δ D clearance : ℝ, ∀ M : ℕ, 0 ≤ gain → gain ≤ 1 →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M) →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedRetainedInput (4 * (base : ℝ)) ζ gain arm δ A D clearance M) := by
  obtain ⟨raw, hRaw, hCap⟩ := exists_eventually_warmQuarterBalancedReferenceCaps_of_occupancy
    (.bounded a) ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hMass
  let A := max raw R₀
  refine ⟨A, hRaw.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  intro gain arm δ D clearance M hGain hGain₁ hOcc hLower
  have hWide := hCap gain hGain hGain₁ hOcc
  have hK := tendsto_densityDilationHealingLength (.bounded a) ρ hρ hρ₀
  unfold EventuallyColdRoundedWitnesses at hLower ⊢
  filter_upwards [hWide, hLower] with nominal hnWide hnLower
  filter_upwards [hnWide, hnLower, hK.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiWide hiLower hiScale
  filter_upwards [hiWide, hiLower] with box hbWide hbLower
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hw : w = .bounded a' := rfl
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
  obtain ⟨C, hC, fiber, sites, hSites, hHome, hSep, hWide⟩ := hbWide mesh V hV hValid
  have hPhysicalWide : BoundedQuarterWideDensityCaps b a' τ S gain μ (6 * torusMeshWidth b.side n)
      (fun i : C ↦ torusMeshCenter b.side i.val) A := by
    have hMono : (Fintype.card C : ℝ≥0∞) * ENNReal.ofReal raw ≤
        (Fintype.card C : ℝ≥0∞) * ENNReal.ofReal A :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact ⟨fun j center hCenter ↦ (hWide.1 j center hCenter).mono (fun _ h ↦ h.trans hMono),
      fun j probe z hProbe hDistance ↦ (hWide.2 j probe z hProbe hDistance).trans hMono⟩
  have hLower' : WarmRoundedBoundedRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M
      b w τ K μ S := hbLower mesh V hV hValid
  have hLowerBounded : WarmRoundedBoundedRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M
      b (.bounded a') τ K μ S := hw ▸ hLower'
  change Nonempty (WarmRoundedBoundedRetainedData (4 * (base : ℝ)) ζ gain arm δ A D clearance M
    b a' τ K μ S)
  obtain ⟨previous, hPrevious, hActive, hRetained⟩ :=
    hLowerBounded C sites hC hHlo hHhi hSites hHome hSep hPhysicalWide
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
    previous := previous
    sector_le := hPrevious
    active := hActive
    wide := hPhysicalWide
    lower := hRetained
  }⟩

end
end BoseEinstein




