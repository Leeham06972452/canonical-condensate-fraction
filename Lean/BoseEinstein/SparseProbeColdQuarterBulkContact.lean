import BoseEinstein.SparseProbeColdQuarterOldBinBudget
import BoseEinstein.SparseProbeColdQuarterInitialContact

/-! Cubic microscopic contact control for the actual bounded cold centered replant. -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option backward.isDefEq.respectTransparency false in
private theorem measurable_sparseProbeColdQuarterCenteredTrim_noise (b : Box) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (side : Fin 2) (x : Torus b.side) {n : ℕ} (j : Fin n) :
    Measurable (fun β ↦ sparseProbeColdBathTrim b.side j (sparseProbeColdQuarterCenteredPath b t τ σ root e side x β)) := by
  have hArg : Measurable (fun β : Bridge.Noise ↦ (e, x, β)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h := (measurable_sparseProbeColdQuarterCenteredPath b t τ σ root side).comp hArg
  exact (measurable_sparseProbeColdBathTrim b.side j).comp h

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- One buffered bin, one relative anchor cell, and one common offset
give a cubic bound for the actual old-dependent retained proposal costs. -/
theorem exists_sparseProbeColdQuarter_bulkContactBudget {Mμ R₀ buffer : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) (hBuffer : 0 < buffer) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I J : Type*} [Fintype I] [Fintype J] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n)) {ε μ A l t u H R gap : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ t → 1 ≤ H → 3 * H ≤ t → 6 * H < full.side.val →
      0 ≤ R → R ≤ u * R₀ →
      ∀ (origin : I → Point) (x : I → Torus full.side) (c₀ : SparseProbeAnchorOffset H),
      BoundedQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      (∀ i k, dist (localTorusPositionProject full.side (origin i) k) (x i k) ≤ 3 * H / 2) →
      ∀ (cell : J → Set (Torus full.side)) (home : I → J),
      (∀ i y, y ∈ cell (home i) → y ∈ sparseProbeRelativeAnchorCell full.side H (origin i) c₀) →
      (∀ i y, y ∈ cell (home i) → ∀ k,
        dist (localTorusPositionProject full.side (origin i) k) (y k) ≤ 3 * H / 2) →
      ∀ (M : ℕ) (side : Fin 2) (j : Fin (sparseProbeWarmBathEvenMesh u t)),
    let b := full.withParticles (m + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    ∀ (roots : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) →
      CanonicalSubperiodArmArray b → I → Finset (Fin b.particles)),
    let active τ σ p i := sparseProbeColdQuarterPrefixRoots b τ σ cell gap M p (roots τ σ p i) side (home i)
    q * ((Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ i, ∑ root ∈ active τ σ p i, ∫⁻ β,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathBulkCost b.side R t buffer j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤
      ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
        (ENNReal.ofReal (u ^ 3) * (ENNReal.ofReal (1 + 2 * A) * K)) := by
  obtain ⟨P, hP, hMajor⟩ := exists_sparseProbeColdQuarterBin_le_reference hBuffer
  obtain ⟨K, hK, hOld⟩ := exists_sparseProbeColdQuarter_oldBinBudget hMμ hR₀
  refine ⟨P * K, ENNReal.mul_ne_top hP hK, ?_⟩
  intro I J _ _ full a T n m hm S ε μ A l t u H R gap hε hμ hA hβ hSide hl ht hClock hu hu₁ hMesh hH
    hSpeed hBox hR hRadius origin x c₀ hWide hx cell home hCell hGuard M side j b v w q Z c roots active
  let N := sparseProbeWarmBathEvenMesh u t
  let s₀ := sparseProbePhaseMeshTime N j.castSucc
  let s₁ := sparseProbePhaseMeshTime N j.succ
  let ρ (i : I) := (sparseProbeColdQuarterBinReference b.side t s₀ s₁ (origin i) c₀ (x i)).law b.side
  let bath (p : CanonicalSubperiodArmArray b) (r : Fin b.particles) :=
    sparseProbeColdBathTrim b.side j (onePathAt r (sparseProbeQuarterSubperiodIncomingPath b t side p))
  let F (i : I) (p : CanonicalSubperiodArmArray b) (γ : ConfigurationPath 1 b.side) :=
    ∑ r : Fin b.particles, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r)
  let B (p : CanonicalSubperiodArmArray b) := ∑ r : Fin b.particles, ∑ i : I,
    ∫⁻ γ, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r) ∂ρ i
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  have hF (i : I) (p : CanonicalSubperiodArmArray b) : Measurable (F i p) :=
    Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp (measurable_id.prodMk measurable_const)
  have hFs (i : I) (p : CanonicalSubperiodArmArray b) (root : Fin b.particles) (γ : ConfigurationPath 1 b.side) :
      (∑ r : Frozen root, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r.val)) ≤ F i p γ := by
    unfold F
    change (∑ r ∈ (Frozen root).attach, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r.val)) ≤ _
    rw [Finset.sum_attach (Frozen root) (fun r : Fin b.particles ↦
      (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ zero_le
  have hPoint (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) :
      (∑ i, ∑ root ∈ active τ σ p i, ∫⁻ β,
        let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
        sparseProbeColdBathBulkCost b.side R t buffer j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ≤ ((M : ℝ≥0∞) * P) * B p := by
    have hSingle (i : I) (root : Fin b.particles) (hr : root ∈ active τ σ p i) :
        (∫⁻ β, let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
          sparseProbeColdBathBulkCost b.side R t buffer j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ≤ P * ∫⁻ γ, F i p γ ∂ρ i := by
      let e := (splitTiltedSubperiodArms b (Frozen root) p).1.1
      let path (β : Bridge.Noise) := sparseProbeColdBathTrim b.side j (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
      have hPath : Measurable path := measurable_sparseProbeColdQuarterCenteredTrim_noise b t τ σ root e side (x i) j
      by_cases hBulk : buffer < t * (s₀ : ℝ)
      · have hGeo := sparseProbeColdQuarterBinMesh_geometry hu hMesh j
        have hTime : t * ((s₁ : ℝ) - (s₀ : ℝ)) ≤ 1 := hGeo.2.2.2.trans (by
          nlinarith only [hu.le, hu₁, mul_nonneg hu.le (sub_nonneg.mpr hu₁)])
        have hLen : (1 : ℝ) / 2 ≤ t := by linarith only [hH, hSpeed]
        have hrCell : staticProbeRootAnchor b τ σ root e.1.1 side ∈ cell (home i) := (Finset.mem_filter.mp hr).2
        have hDom : Bridge.law.map path ≤ P • ρ i := hMajor b hLen hSpeed hBox τ σ root e side (x i) (origin i)
          c₀ s₀ s₁ (sparseProbePhaseMeshTime_le j) hGeo.1 hGeo.2.1 hGeo.2.2.1 hTime hBulk.le (hx i)
          (hGuard i _ hrCell) (hCell i _ hrCell)
        have hK (β : Bridge.Noise) : sparseProbeColdBathBulkCost b.side R t buffer j
            (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side) ≤ F i p (path β) := by
          unfold sparseProbeColdBathBulkCost
          rw [ite_eq_left hBulk]
          simp only [e, sparseProbeColdQuarterFrozenPath_split]
          exact hFs i p root (path β)
        refine (lintegral_mono hK).trans ?_
        rw [← lintegral_map (hF i p) hPath]
        refine (lintegral_mono' hDom le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul]
      · have hZero (β : Bridge.Noise) : sparseProbeColdBathBulkCost b.side R t buffer j
            (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
            (sparseProbeColdQuarterFrozenPath b t root e side) = 0 := by
          unfold sparseProbeColdBathBulkCost
          exact ite_eq_right hBulk
        change (∫⁻ β, sparseProbeColdBathBulkCost b.side R t buffer j
          (sparseProbeColdQuarterCenteredPath b t τ σ root e side (x i) β)
          (sparseProbeColdQuarterFrozenPath b t root e side) ∂Bridge.law) ≤ _
        simp only [hZero, lintegral_zero, zero_le]
    calc
      _ ≤ ∑ i, ∑ root ∈ active τ σ p i, P * ∫⁻ γ, F i p γ ∂ρ i :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun root hr ↦ hSingle i root hr
      _ ≤ ∑ i, ((M : ℝ≥0∞) * P) * ∫⁻ γ, F i p γ ∂ρ i := by
        apply Finset.sum_le_sum
        intro i _
        have hCount : (active τ σ p i).card ≤ M := card_sparseProbeColdQuarterRetainedAnchorCell_le
          b τ σ p _ cell _ M side (home i) (fun _ h ↦ (Finset.mem_filter.mp h).2)
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul' (by exact_mod_cast hCount) le_rfl
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        change (∑ i, ∫⁻ γ, F i p γ ∂ρ i) = B p
        unfold F B
        have hSum (i : I) : (∫⁻ γ, ∑ r : Fin b.particles,
            (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r) ∂ρ i) =
            ∑ r : Fin b.particles, ∫⁻ γ, (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ, bath p r) ∂ρ i :=
          lintegral_finsetSum _ (fun _ _ ↦
            (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
              (measurable_id.prodMk measurable_const))
        simp_rw [hSum]
        exact Finset.sum_comm
  have hOld' := hOld full a T hm S hε hμ hA hβ hSide hl ht hClock hu hu₁ hMesh hH hR hRadius origin x c₀ hWide hx side j
  change q * ((Z⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∫⁻ p, B p ∂ν τ σ) ≤ _ at hOld'
  have hBath (r : Fin b.particles) : Measurable (fun p ↦ bath p r) :=
    (measurable_sparseProbeColdBathTrim b.side j).comp
      ((onePathAt_continuous r).measurable.comp (measurable_sparseProbeQuarterSubperiodIncomingPath b t side))
  have hB : Measurable B := by
    apply Finset.measurable_fun_sum
    intro r _
    apply Finset.measurable_fun_sum
    intro i _
    let ref := sparseProbeColdQuarterBinReference b.side t s₀ s₁ (origin i) c₀ (x i)
    let read := sparseProbeOrientBin b.side ref.reverse ∘ sparseProbeReadBinRecord b.side
    have hRead : Measurable read := (measurable_sparseProbeOrientBin _ _).comp (measurable_sparseProbeReadBinRecord _)
    have : SFinite (ρ i) := by
      change SFinite ((sparseProbeReferenceBinRecord ref.center ref.startVariance ref.incrementVariance ref.bridgeScale).map read)
      rw [← map_sparseProbeReferenceRecordFromNoise, Measure.map_map hRead (measurable_sparseProbeReferenceRecordFromNoise _ _ _ _)]
      infer_instance
    have h : Measurable (fun p : ConfigurationPath 1 b.side × CanonicalSubperiodArmArray b ↦
        (sparseProbeBinContact b.side R).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, bath p.2 r)) :=
      (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
        (measurable_fst.prodMk ((hBath r).comp measurable_snd))
    exact h.lintegral_prod_left'
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦
    lintegral_mono (hPoint τ σ)))).trans ?_
  simp only [lintegral_const_mul _ hB, ← Finset.mul_sum]
  rw [mul_left_comm (Z⁻¹ * c ^ 2), mul_left_comm q]
  exact (mul_le_mul' (a := ((M : ℝ≥0∞) * P)) le_rfl hOld').trans_eq (by ac_rfl)

end
end BoseEinstein
