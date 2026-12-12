import BoseEinstein.SparseProbeHardSphereColdQuarterFixedOffset

/-! # The total centered replant loss on the balanced hard-sphere quarter cells -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For retained old roots satisfying the physical anchor gates, the exact
centered contact loss has the initial, old-motion, and bulk budgets summed
over all arms, relative cells, and quarter offsets. -/
theorem exists_hardSphereColdQuarter_retainedBathBudget {Mμ R₀ : ℝ}
    (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℝ≥0∞, K₀ ≠ ∞ ∧
    ∀ buffer > (0 : ℝ), ∃ K₁ : ℝ≥0∞, K₁ ≠ ∞ ∧
    ∀ {I Q : Type*} [Fintype I] [Fintype Q] (full : Box) (a : SideLength) (T : Temperature)
      {n m : ℕ} (hn : 0 < n) (hm : m + 1 ≤ full.particles) (sites : I × Q ↪ Child n)
      {ε μ A l t u H rStay rClear : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      0 < interactionPartitionFunction full (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles m) (.hardSphere a) T →
      0 < interactionPartitionFunction (full.withParticles (m + 1)) (.hardSphere a) T →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ t → 1 ≤ H → 3 * H ≤ t → 6 * H < full.side.val →
      a.val ≤ u * R₀ → 0 < rStay → 0 < rClear → rStay + a.val ≤ 1 →
      ∀ (origin : I → Point),
      let S := Finset.univ.map sites
      SparseProbeQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      ∀ (M : ℕ) (cutoff : Time), 0 < (cutoff : ℝ) → t * (cutoff : ℝ) ≤ 1 / 4 →
      let b := full.withParticles (m + 1)
      let v := Interaction.hardSphere a
      let w := sparseProbeQuarterField full.side S ε
      let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
      let D₀ := torusTrimmedMeshCell full.side (fun _ ↦ ⟨0, hn⟩) (3 / 8)
      let N := sparseProbeWarmBathEvenMesh u t
      buffer + t / (N : ℝ) ≤ t * (cutoff : ℝ) →
      (∀ (k : Q), ∀ z ∈ D₀, ∀ (i : I) j,
        dist (localTorusPositionProject full.side (origin i) j)
          ((z + sparseProbeMeshCoreShift full.side (sites (i, k))) j) ≤ 3 * H / 2) →
      ∀ (old : QuarterRetainedOldTest b (m := n)),
      (∀ τ σ root h, Measurable (old τ σ root (sites h))) →
      (∀ τ σ root h p, old τ σ root (sites h) p ≤ 1) →
      (∀ τ σ root (i : I) (k : Q) (p : CanonicalSubperiodArmArray b),
        let sample := splitTiltedSubperiodArms b (Frozen root) p
        old τ σ root (sites (i, k)) sample ≠ 0 →
        sample ∈ quarterSubperiodAnchorPass b τ σ root (sparseProbeColdQuarterAnchorCell b.side H origin)
          {z | torusDistance b.side z.1 z.2 ≤ a.val + rStay + rClear} M ∧
        ∀ d j, dist (localTorusPositionProject b.side (origin i) j)
          (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) d j) ≤ 3 * H / 2) →
      q * quarterRetainedRootMean b v T l ht S w old
        (fun τ σ root i e ↦ ENNReal.ofReal (hardSphereQuarterCenteredBathLoss b a t τ σ root i e)) ≤
        (Fintype.card Q : ℝ≥0∞) *
          ((2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) *
            (ENNReal.ofReal (C * (Real.sqrt (2 * t * (cutoff : ℝ)) / rStay) ^ 3) +
              (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 3 ^ 3)) *
                (ENNReal.ofReal (Real.sqrt (t * (cutoff : ℝ)) / (rClear / 2)) * K₀) +
              ENNReal.ofReal (2 * u * t) * (ENNReal.ofReal (1 + 2 * A) * K₁))) *
          ENNReal.ofReal ((torusMeshWidth full.side n / 4) ^ 3) := by
  obtain ⟨C, hC, K₀, hK₀, hBuffered⟩ :=
    exists_sparseProbeHardSphereColdQuarter_fixedOffsetBudget hMμ hR₀
  refine ⟨C, hC, K₀, hK₀, ?_⟩
  intro buffer hBuffer
  obtain ⟨K₁, hK₁, hFixed⟩ := hBuffered buffer hBuffer
  refine ⟨K₁, hK₁, ?_⟩
  intro I Q _ _ full a T n m hn hm sites ε μ A l t u H rStay rClear hε hμ hA hβ hSide
    hZ hZA hZB hl ht hClock hu hu₁ hMesh hH hSpeed hBox hR hrStay hrClear hStay origin S hWide
    M cutoff hCutoff hShort b v w q D₀ N hCover hTargets old hOld hOld₁ hGates
  have hN : 0 < N := by
    have hMesh₄ : 4 * u ^ 2 ≤ t := by nlinarith only [hMesh, sq_nonneg u]
    have h := (sparseProbeWarmBathEvenMesh_bounds hu hMesh₄).1
    exact (by decide : 0 < 4).trans_le h
  refine quarterRetainedRootMean_hardSphereColdBathLoss_le_of_fixedOffset
    b a T hl ht hn hN sites w q old hOld buffer cutoff hCutoff hCover _ ?_
  intro k z hz
  let x (i : I) := z + sparseProbeMeshCoreShift b.side (sites (i, k))
  let ν τ σ := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  let partition := canonicalStaticFieldLoopMeasure b v T w (-1) univ
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let O (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) (p : CanonicalSubperiodArmArray b) :=
    old τ σ root (sites (i, k)) (splitTiltedSubperiodArms b (Frozen root) p)
  let roots τ σ p i := Finset.univ.filter fun root ↦ O τ σ i root p ≠ 0
  have hO (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) :
      Measurable (O τ σ i root) := (hOld τ σ root (i, k)).comp
        (splitTiltedSubperiodArms b (Frozen root)).measurable
  have hRoots (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) :
      MeasurableSet {p | root ∈ roots τ σ p i} := by
    have h : {p | root ∈ roots τ σ p i} = {p | O τ σ i root p = 0}ᶜ := by
      ext p
      simp [roots]
    exact h ▸ (measurableSet_eq_fun (hO τ σ i root) measurable_const).compl
  have hFixed' := hFixed full a T hm S hε hμ hA hβ hSide hZ hZA hZB hl ht hClock
    hu hu₁ hMesh hH hSpeed hBox hR hrStay hrClear hStay origin x hWide (hTargets k z hz)
    M cutoff hCutoff hShort roots hRoots
    (fun τ σ p i root hr ↦ (hGates τ σ root i k p (Finset.mem_filter.mp hr).2).1)
    (fun τ σ p i root hr ↦ (hGates τ σ root i k p (Finset.mem_filter.mp hr).2).2)
  let charge (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) (p : CanonicalSubperiodArmArray b) :=
    sparseProbeColdQuarterBathCharge b t τ σ root
      (splitTiltedSubperiodArms b (Frozen root) p).1.1 a.val buffer N cutoff (x i)
  let F (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) (p : CanonicalSubperiodArmArray b) :=
    charge τ σ i root p * O τ σ i root p
  have hF (τ σ : Equiv.Perm (Fin b.particles)) (i : I) (root : Fin b.particles) :
      Measurable (F τ σ i root) := by
    have hExt := measurable_fst.fst.comp (splitTiltedSubperiodArms b (Frozen root)).measurable
    exact ((measurable_sparseProbeColdQuarterBathCharge b t τ σ root a.val buffer N cutoff).comp
      (hExt.prodMk measurable_const)).mul (hO τ σ i root)
  have hRead (τ σ : Equiv.Perm (Fin b.particles)) :
      (∑ root : Fin b.particles, ∑ i : I, ∫⁻ p, F τ σ i root p ∂ν τ σ) =
        ∫⁻ p, ∑ i, ∑ root : Fin b.particles, F τ σ i root p ∂ν τ σ := by
    rw [Finset.sum_comm]
    simp_rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_fun_sum _ (fun root _ ↦ hF τ σ i root)),
      lintegral_finsetSum _ (fun root _ ↦ hF τ σ _ root)]
  have hDrop (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b) :
      (∑ i, ∑ root : Fin b.particles, F τ σ i root p) ≤
        ∑ i, ∑ root ∈ roots τ σ p i, charge τ σ i root p := by
    apply Finset.sum_le_sum
    intro i _
    rw [show roots τ σ p i = Finset.univ.filter (fun root ↦ O τ σ i root p ≠ 0) from rfl, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro root _
    by_cases h : O τ σ i root p = 0
    · simp [F, h]
    · rw [ite_eq_left h]
      exact (mul_le_mul' le_rfl (hOld₁ τ σ root (i, k) _)).trans_eq (mul_one _)
  change (q * (partition⁻¹ * c ^ 2)) *
    (∑ τ, ∑ σ, ∑ root : Fin b.particles, ∑ i : I, ∫⁻ p, F τ σ i root p ∂ν τ σ) ≤ _
  simp_rw [hRead]
  simpa only [mul_assoc] using
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦
      Finset.sum_le_sum fun σ _ ↦ lintegral_mono (hDrop τ σ)))).trans hFixed'

/-- At an active sector the normalized weight is one. When the chart width
is at most a fixed multiple of the supply radius, the scalar tolerance makes
the entire contact loss at most one quarter of the coarse supply. -/
theorem hardSphereColdQuarter_activeBathLoss_le_supply
    {I Q : Type*} [Fintype I] [Fintype Q] (full : Box) (a : SideLength) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction full (.hardSphere a) T)
    {n : ℕ} (sites : I × Q ↪ Child n) (j : Fin (full.particles + 1))
    {ε μ l t H R L δ : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hR : 0 < R) (hL : 0 < L) (hChart : H ≤ L * R) (hδ : 0 < δ) (M : ℕ)
    (E : ℝ≥0∞) :
    let S := Finset.univ.map sites
    let b := full.withParticles j
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ j)
    let vol := (torusMeshWidth full.side n / 4) ^ 3
    let η := δ / (8 * (5 * L) ^ 3 * ((M : ℝ) + 1))
    staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ j →
    E ≤ ENNReal.ofReal η →
    ∀ old : QuarterRetainedOldTest b (m := n),
      let loss := quarterRetainedRootMean b v T l ht S w old
        (fun τ σ root i e ↦ ENNReal.ofReal (hardSphereQuarterCenteredBathLoss b a t τ σ root i e))
      q * loss ≤ (Fintype.card Q : ℝ≥0∞) *
        ((2 * ENNReal.ofReal ((5 * H) ^ 3)) * ((Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞)) * E) *
        ENNReal.ofReal vol →
      loss ≤ ENNReal.ofReal (δ / 4 * ((S.card : ℝ) * R ^ 3) * vol) := by
  intro S b v w q vol η hActive hError old loss hBath
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (x : Torus full.side) : |w x| ≤ ε / (torusMeshWidth full.side n) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  have hq : q = 1 := by
    dsimp only [q]
    rw [staticFieldSectorWeight_eq_one_of_active full v T hw hwAbs (-1) μ j hZ hActive, ENNReal.ofReal_one]
  rw [hq, one_mul] at hBath
  refine hBath.trans ((mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hError)) le_rfl).trans ?_)
  have hVol : 0 ≤ vol := pow_nonneg
    (div_nonneg (div_nonneg full.side.property.le (Nat.cast_nonneg n)) (by norm_num)) 3
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hPow : (5 * H) ^ 3 ≤ (5 * L) ^ 3 * R ^ 3 := calc
    _ ≤ (5 * (L * R)) ^ 3 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hChart (by norm_num)) 3
    _ = _ := by ring
  let D := (5 * L) ^ 3
  have hD : 0 < D := by dsimp only [D]; positivity
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hCoeff : 2 * D * M * η ≤ δ / 4 := by
    calc
      _ ≤ 2 * D * ((M : ℝ) + 1) * η := by gcongr; linarith only
      _ = _ := by dsimp only [D, η]; field_simp; ring
  have hScale : 2 * (5 * H) ^ 3 * M * η ≤ δ / 4 * R ^ 3 := calc
    _ ≤ 2 * (D * R ^ 3) * M * η := by
      gcongr
    _ = (2 * D * M * η) * R ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (by positivity)
  have hCard : (S.card : ℝ) = (Fintype.card Q : ℝ) * (Fintype.card I : ℝ) := by
    simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm]
  rw [← ENNReal.ofReal_natCast (Fintype.card Q), ← ENNReal.ofReal_natCast (Fintype.card I),
    ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card I)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (5 * H) ^ 3),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (5 * H) ^ 3 * ((Fintype.card I : ℝ) * M)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card Q)), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hCard]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ (Fintype.card Q : ℝ) * Fintype.card I)) hVol
  linarith only [h]

end
end BoseEinstein
