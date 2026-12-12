import BoseEinstein.SparseProbeHardSphereColdQuarterOffset
import BoseEinstein.SparseProbeColdQuarterChargeAssembly

/-! # Sum the physical hard-sphere replant charges at a fixed offset -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

open private measurable_staticProbeRootAnchor from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option backward.isDefEq.respectTransparency false in
private theorem coldQuarter_measurable_armPiece (b : Box) (t R buffer : ℝ) {n : ℕ} (cutoff : Time)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (d : Fin 2) (k : Option (Fin n)) (x : Torus b.side) :
    Measurable (fun p : CanonicalSubperiodArmArray b × Bridge.Noise ↦
      sparseProbeColdQuarterChargePiece b t R buffer cutoff τ σ root
        (splitTiltedSubperiodArms b (Frozen root) p.1).1.1 d k x p.2) := by
  let split := splitTiltedSubperiodArms b (Frozen root)
  have hE : Measurable (fun p : CanonicalSubperiodArmArray b × Bridge.Noise ↦ (split p.1).1.1) :=
    measurable_fst.fst.comp (split.measurable.comp measurable_fst)
  have hArg : Measurable (fun p : CanonicalSubperiodArmArray b × Bridge.Noise ↦ ((split p.1).1.1, x, p.2)) :=
    hE.prodMk (measurable_const.prodMk measurable_snd)
  have h := (measurable_sparseProbeColdQuarterChargePiece b t R buffer cutoff τ σ root d k).comp hArg
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem coldQuarter_measurable_anchor (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (d : Fin 2) :
    Measurable (fun p : CanonicalSubperiodArmArray b ↦ staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) d) := by
  let split := splitTiltedSubperiodArms b (Frozen root)
  have h := (measurable_staticProbeRootAnchor b τ σ root d).comp (measurable_fst.fst.comp split.measurable)
  exact h

private theorem coldQuarter_evenMesh_mul_cube_le {t u : ℝ} (hu : 0 < u) (hMesh : 8 * u ^ 2 ≤ t) :
    (sparseProbeWarmBathEvenMesh u t : ℝ≥0∞) * ENNReal.ofReal (u ^ 3) ≤ ENNReal.ofReal (2 * u * t) := by
  let n := sparseProbeWarmBathEvenMesh u t
  have hSmall : 4 * u ^ 2 ≤ t := by nlinarith only [hMesh, sq_nonneg u]
  have h := (le_div_iff₀ (sq_pos_of_pos hu)).mp (sparseProbeWarmBathEvenMesh_bounds hu hSmall).2.2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right h hu.le])

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After summing the actual early and late costs at one common offset,
the cold hard-sphere contact error is cubic in the anchor-chart width and
linear in the arm duration times the microscopic spatial scale. -/
theorem exists_sparseProbeHardSphereColdQuarter_fixedOffsetBudget {Mμ R₀ : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℝ≥0∞, K₀ ≠ ∞ ∧
    ∀ buffer > (0 : ℝ), ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧
    ∀ {I : Type*} [Fintype I] (full : Box) (a : SideLength) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n))
      {ε μ A l t u H rStay rClear : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      0 < interactionPartitionFunction full (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles m) (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles (m + 1)) (.hardSphere a) T →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ t → 1 ≤ H → 3 * H ≤ t → 6 * H < full.side.val →
      a.val ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.val ≤ 1 →
      ∀ (origin : I → Point) (x : I → Torus full.side),
      SparseProbeQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      (∀ i k, dist (localTorusPositionProject full.side (origin i) k) (x i k) ≤ 3 * H / 2) →
      ∀ (M : ℕ) (cutoff : Time), 0 < (cutoff : ℝ) → t * (cutoff : ℝ) ≤ 1 / 4 →
    let b := full.withParticles (m + 1)
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let partition := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let cell := sparseProbeColdQuarterAnchorCell b.side H origin
    let near := {z : Torus b.side × Torus b.side | torusDistance b.side z.1 z.2 ≤ a.val + rStay + rClear}
    let N := sparseProbeWarmBathEvenMesh u t
    ∀ (roots : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) →
      CanonicalSubperiodArmArray b → I → Finset (Fin b.particles)),
    (∀ τ σ i root, MeasurableSet {p | root ∈ roots τ σ p i}) →
    (∀ τ σ p i root, root ∈ roots τ σ p i → splitTiltedSubperiodArms b (Frozen root) p ∈
      quarterSubperiodAnchorPass b τ σ root cell near M) →
    (∀ τ σ p i root, root ∈ roots τ σ p i → ∀ d j, dist (localTorusPositionProject b.side (origin i) j)
      (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) d j) ≤ 3 * H / 2) →
    q * ((partition⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ i, ∑ root ∈ roots τ σ p i,
        sparseProbeColdQuarterBathCharge b t τ σ root (splitTiltedSubperiodArms b (Frozen root) p).1.1
          a.val buffer N cutoff (x i)) ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤
      (2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
        (ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3) +
          (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 3 ^ 3)) *
            (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K₀) +
          ENNReal.ofReal (2 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₁)) := by
  obtain ⟨C, hC, K₀, hK₀, hInit⟩ := exists_sparseProbeHardSphereColdQuarter_initialContactBudget hMμ
  refine ⟨C, hC, K₀, hK₀, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₁, hK₁, hBin⟩ := exists_sparseProbeHardSphereColdQuarter_bulkContactBudget hMμ hR₀ hBuffer
  refine ⟨K₁, hK₁, ?_⟩
  intro I _ full a T n m hm S ε μ A l t u H rStay rClear hε hμ hA hβ hSide hZ hZA hZB hl ht hClock hu hu₁ hMesh hH hSpeed
    hBox hR hrStay hrClear hStay origin x hWide hx M cutoff hCutoff hShort b v w q partition c cell near N roots hRoots hGate hChart
  let Cₛ := SparseProbeAnchorOffset H
  let J := Fin 2 × Cₛ × Option (Fin N)
  let gap := a.val + rStay + rClear
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let W := (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)
  let E₀ := ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3) +
    (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 3 ^ 3)) *
      (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K₀)
  let E₁ := ENNReal.ofReal (1 + 2 * A) * K₁
  let center (g : Cₛ) (i : I) := localTorusPositionProject b.side (sparseProbeAnchorOffsetCenter H (origin i) g)
  let active τ σ p (d : Fin 2) (g : Cₛ) (i : I) :=
    sparseProbeColdQuarterPrefixRoots b τ σ cell gap M p (roots τ σ p i) d (i, g)
  let piece (z : J) τ σ p (i : I) (root : Fin b.particles) (β : Bridge.Noise) :=
    sparseProbeColdQuarterChargePiece b t a.val buffer cutoff τ σ root
      (splitTiltedSubperiodArms b (Frozen root) p).1.1 z.1 z.2.2 (x i) β
  let F (z : J) τ σ (p : CanonicalSubperiodArmArray b) := ∑ i, ∑ root ∈ active τ σ p z.1 z.2.1 i,
    ∫⁻ β, piece z τ σ p i root β ∂Bridge.law
  let mean (z : J) := (q * (partition⁻¹ * c ^ 2)) * (∑ τ, ∑ σ, ∫⁻ p, F z τ σ p ∂ν τ σ)
  have hM (z : J) (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) :
      Measurable (fun p : CanonicalSubperiodArmArray b × Bridge.Noise ↦ piece z τ σ p.1 i root p.2) :=
    coldQuarter_measurable_armPiece b t a.val buffer cutoff τ σ root z.1 z.2.2 (x i)
  have hActive (τ σ : Equiv.Perm (Fin b.particles)) (d : Fin 2) (g : Cₛ) (i : I) (root : Fin b.particles) :
      MeasurableSet {p | root ∈ active τ σ p d g i} := by
    have hEq : {p | root ∈ active τ σ p d g i} = {p | root ∈ roots τ σ p i} ∩
        (fun p : CanonicalSubperiodArmArray b ↦ staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) d) ⁻¹' cell (i, g) := by
      ext p
      constructor
      · intro h
        obtain ⟨h', hCell⟩ := Finset.mem_filter.mp h
        exact ⟨(Finset.mem_filter.mp h').1, hCell⟩
      · rintro ⟨hr, hc⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, hGate τ σ p i root hr⟩, hc⟩
    rw [hEq]
    exact (hRoots τ σ i root).inter ((coldQuarter_measurable_anchor b τ σ root d)
      (measurableSet_sparseProbeColdQuarterAnchorCell b.side H origin (i, g)))
  have hF (z : J) (τ σ : Equiv.Perm (Fin b.particles)) : Measurable (F z τ σ) := by
    change Measurable (fun p ↦ ∑ i, ∑ root ∈ active τ σ p z.1 z.2.1 i, ∫⁻ β, piece z τ σ p i root β ∂Bridge.law)
    simp only [sparseProbeColdQuarterPrefixRoots, active]
    change Measurable (fun p ↦ ∑ i, ∑ root ∈ active τ σ p z.1 z.2.1 i, ∫⁻ β, piece z τ σ p i root β ∂Bridge.law)
    have hEq (p : CanonicalSubperiodArmArray b) (i : I) :
        (∑ root ∈ active τ σ p z.1 z.2.1 i, ∫⁻ β, piece z τ σ p i root β ∂Bridge.law) =
        ∑ root : Fin b.particles, if root ∈ active τ σ p z.1 z.2.1 i then ∫⁻ β, piece z τ σ p i root β ∂Bridge.law else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hEq]
    exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun root _ ↦
      ((hM z τ σ i root).lintegral_prod_right').ite (hActive τ σ z.1 z.2.1 i root) measurable_const
  have hPoint (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) :
      (∑ i, ∑ root ∈ roots τ σ p i,
        sparseProbeColdQuarterBathCharge b t τ σ root (splitTiltedSubperiodArms b (Frozen root) p).1.1
          a.val buffer N cutoff (x i)) ≤ ∑ z : J, F z τ σ p := by
    have hLocal (i : I) := sparseProbeColdQuarterCharge_le_sum_relative b t τ σ p origin x i (roots τ σ p i)
      M N cutoff (hGate τ σ p i) (hChart τ σ p i) (R := a.val) (buffer := buffer)
    dsimp only at hLocal
    refine (Finset.sum_le_sum (fun i _ ↦ hLocal i)).trans_eq ?_
    have hNoise (d : Fin 2) (g : Cₛ) (i : I) (root : Fin b.particles) :
        (∫⁻ β, piece (d, g, none) τ σ p i root β + ∑ j : Fin N, piece (d, g, some j) τ σ p i root β ∂Bridge.law) =
          ∑ j : Option (Fin N), ∫⁻ β, piece (d, g, j) τ σ p i root β ∂Bridge.law := by
      have hMeas (j : Option (Fin N)) : Measurable (piece (d, g, j) τ σ p i root) := by
        have hArg : Measurable (fun β : Bridge.Noise ↦ (p, β)) := measurable_prodMk_left
        have h := (hM (d, g, j) τ σ i root).comp hArg
        exact h
      refine (lintegral_congr (fun β ↦ (Fintype.sum_option (fun j ↦ piece (d, g, j) τ σ p i root β)).symm)).trans ?_
      exact lintegral_finsetSum _ (fun j _ ↦ hMeas j)
    change (∑ i, ∑ d : Fin 2, ∑ g : Cₛ, ∑ root ∈ active τ σ p d g i,
      ∫⁻ β, piece (d, g, none) τ σ p i root β + ∑ j : Fin N, piece (d, g, some j) τ σ p i root β ∂Bridge.law) = _
    simp_rw [hNoise]
    simp only [J, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Fin 2)))]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset Cₛ))]
    apply Finset.sum_congr rfl
    intro g _
    have hComm (i : I) :
        (∑ root ∈ active τ σ p d g i, ∑ j : Option (Fin N), ∫⁻ β, piece (d, g, j) τ σ p i root β ∂Bridge.law) =
        ∑ j : Option (Fin N), ∑ root ∈ active τ σ p d g i, ∫⁻ β, piece (d, g, j) τ σ p i root β ∂Bridge.law := Finset.sum_comm
    simp_rw [hComm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset (Option (Fin N))))]
  have hBoundMean (d : Fin 2) (g : Cₛ) : mean (d, g, none) ≤ W * E₀ := by
    have hCenter (i : I) : torusDistance b.side (localTorusPositionProject b.side (origin i)) (center g i) ≤ 6 * H := by
      have h := sparseProbeAnchorOffset_referenceMean_near b.side hH (origin i) g (x i) (hx i) 0 true
      have hEq : Bridge.mean (sparseProbeAnchorOffsetCenter H (origin i) g) (sparseProbeCoarseLift b.side (origin i) (x i)) 0 =
          sparseProbeAnchorOffsetCenter H (origin i) g := by
        ext j
        change (1 - 0) * _ + 0 * _ = _
        ring
      simpa only [ite_true, center, hEq] using h
    have h := hInit full a T hm S (R := a.val) hε hμ hA hβ hSide hZ hZA hZB hl ht hClock hBox hSpeed hrStay hrClear
      (by norm_num : (0 : ℝ) ≤ 2) origin x (center g) hWide hCenter hx cell (fun i ↦ (i, g))
      (fun i y hy ↦ by
        have h := sparseProbeColdQuarterAnchorCell_centerDist b.side H origin i g hy
        change torusDistance full.side (center g i) y ≤ 1 at h
        linarith only [h, hStay])
      (fun _ _ hy ↦ hy.2) M d cutoff hCutoff hShort roots
    have hSw (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) :
        (∫⁻ β, ∑ i, ∑ root ∈ active τ σ p d g i, piece (d, g, none) τ σ p i root β ∂Bridge.law) = F (d, g, none) τ σ p := by
      have hm' (i : I) (root : Fin b.particles) : Measurable (piece (d, g, none) τ σ p i root) := by
        have hArg : Measurable (fun β : Bridge.Noise ↦ (p, β)) := measurable_prodMk_left
        have h := (hM (d, g, none) τ σ i root).comp hArg
        exact h
      rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_fun_sum _ (fun root _ ↦ hm' i root))]
      simp_rw [lintegral_finsetSum _ (fun root _ ↦ hm' _ root)]
      rfl
    change q * ((partition⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∫⁻ p, ∫⁻ β,
      ∑ i, ∑ root ∈ active τ σ p d g i, piece (d, g, none) τ σ p i root β ∂Bridge.law ∂ν τ σ) ≤ _ at h
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
    simp_rw [hSw] at h
    unfold mean
    rw [mul_assoc]
    exact h
  have hBoundBin (d : Fin 2) (g : Cₛ) (j : Fin N) : mean (d, g, some j) ≤ W * (ENNReal.ofReal (u ^ 3) * E₁) := by
    have h := hBin full a T hm S (gap := gap) hε hμ hA hβ hSide hZ hZA hZB hl ht hClock hu hu₁ hMesh hH hSpeed hBox
      a.property.le hR origin x g hWide hx cell (fun i ↦ (i, g)) (fun _ _ hy ↦ hy.1) (fun _ _ hy ↦ hy.2) M d j roots
    unfold mean
    rw [mul_assoc]
    exact h
  have hMeanSum : q * ((partition⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∫⁻ p, ∑ z : J, F z τ σ p ∂ν τ σ) = ∑ z, mean z := by
    simp_rw [lintegral_finsetSum _ (fun z _ ↦ hF z _ _), Finset.sum_comm (t := (Finset.univ : Finset J))]
    rw [← mul_assoc, Finset.mul_sum]
  have hCellCount : (Fintype.card Cₛ : ℝ≥0∞) ≤ ENNReal.ofReal ((5 * H) ^ 3) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_sparseProbeAnchorOffset_le hH)
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦
    Finset.sum_le_sum fun σ _ ↦ lintegral_mono (hPoint τ σ)))).trans ?_
  rw [hMeanSum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  refine (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun g _ ↦ add_le_add (hBoundMean d g)
    (Finset.sum_le_sum fun j _ ↦ hBoundBin d g j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hMeshScale := coldQuarter_evenMesh_mul_cube_le hu hMesh
  calc
    _ = (2 * (Fintype.card Cₛ : ℝ≥0∞)) * W * (E₀ + ((N : ℝ≥0∞) * ENNReal.ofReal (u ^ 3)) * E₁) := by
      ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hCellCount) le_rfl)
      (add_le_add le_rfl (mul_le_mul' hMeshScale le_rfl))

end
end BoseEinstein
