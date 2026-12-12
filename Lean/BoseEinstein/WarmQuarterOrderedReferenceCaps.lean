import BoseEinstein.WarmQuarterOrderedNativePressure
import BoseEinstein.WarmRoundedQuarterLongLayout

/-! The actual coarse reference layout shares a uniform cap across gain and clock choices. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical Topology

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh
open private torusTrimmedMeshInterval torusMeshInterval from BoseEinstein.TorusUniformMesh
open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh

noncomputable section

private theorem WarmQuarterWideDensityCaps.mono_reach
    (b : Box) (v : Interaction) (T : Temperature) {m : ℕ} (S : Finset (Child m))
    {gain μ a d D : ℝ} {I : Type*} [Fintype I] (reference : I → Torus b.side)
    (h : d ≤ D) (hCap : WarmQuarterWideDensityCaps b v T S gain μ D reference a) :
    WarmQuarterWideDensityCaps b v T S gain μ d reference a :=
  ⟨fun j centers hCenter ↦ hCap.1 j centers (fun i ↦ (hCenter i).trans h),
    fun j Q z hQ hNear ↦ hCap.2 j Q z hQ (fun i x hx ↦ (hNear i x hx).trans h)⟩

set_option maxHeartbeats 1900000 in
/-- On the native coarse cubes the wide caps hold on six coarse widths,
uniformly for all quarter-field gains between zero and one. -/
theorem exists_warmQuarterBalancedReferenceCaps_of_occupancy
    {base : ℕ} (hBase : 0 < base) {M β₀ mass : ℝ} (hβ₀ : 0 < β₀) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box) (v : Interaction) (τ : Temperature)
      (_hZ : 0 < interactionPartitionFunction b v τ)
      {m n N : ℕ} (_hMesh : m = n * N) (_hn : 0 < n) (_hN : 0 < N)
      {gain K μ ζ : ℝ}, 0 ≤ gain → gain ≤ 1 → 1 ≤ K → β₀ ≤ τ.val⁻¹ → τ.val⁻¹ ≤ K ^ 2 →
      4 * K < b.side.val → v.scatteringLength * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M → ζ ≤ 1 →
      b.density ≤ 2 → 4 * K ≤ torusMeshWidth b.side n →
      torusMeshWidth b.side n ≤ (base : ℝ) * (4 * K) → torusMeshWidth b.side m ≤ K →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b v τ - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) v τ) →
      ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
      ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
      let S := subperiodWitnessSites V hValid
      WarmRoundedQuarterCoarseOccupancy gain mass b v τ K μ S →
      ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ, ∃ sites : C × Fin fiber ↪ Child m,
        Finset.univ.map sites = S ∧
        (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) ∧
        Pairwise (fun i j : C ↦ 30 * torusMeshWidth b.side n ≤
          torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) ∧
        WarmQuarterWideDensityCaps b v τ S gain μ (6 * torusMeshWidth b.side n)
          (fun i : C ↦ torusMeshCenter b.side i.val) A := by
  let energy := 2 * ((base : ℝ) ^ 3 * 216) / 64 + β₀⁻¹
  have hEnergy : 0 ≤ energy := by dsimp only [energy]; positivity
  obtain ⟨A, hA, hCap⟩ := exists_warmQuarter_commonTranslateWideCap M (24 * (base : ℝ)) hβ₀ hMass hEnergy
  refine ⟨A, hA, ?_⟩
  intro b v τ hZ m n N hMesh hn hN gain K μ ζ hGain hGain₁ hK hβ hβK hSide huK hμ hμK hζ
    hDensity hHlo hHhi hFine hSupport V hV hValid S hOcc
  subst m
  let r := torusMeshWidth b.side (n * N)
  let H := torusMeshWidth b.side n
  let R := 4 * K / r
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr (Nat.mul_pos hn hN))
  have hH : H = r * N := by
    dsimp only [H, r, torusMeshWidth]
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne', show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
  have hR : 1 ≤ R := by
    apply (le_div_iff₀ hr).mpr
    simp only [one_mul]
    linarith only [hFine, hK₀]
  have hSize : (N : ℝ) ≤ (base : ℝ) * R := by
    dsimp only [R]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).mpr
    rwa [mul_comm (N : ℝ) r, ← hH]
  obtain ⟨C, hC, fiber, e, hSep, hParent, hFiber⟩ :=
    exists_warmQuarterBalancedBathLayout b.side hn hN V hV hValid
  let f : C × Fin fiber ≃ S := (Equiv.prodComm _ _).trans e
  let sites := f.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨C, hC, fiber, sites, ?_, ?_, hSep, ?_⟩
  · ext site
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).property,
      fun hj ↦ ⟨f.symm ⟨site, hj⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩⟩
  · intro i q
    let j := sites (i, q)
    have hCenter : torusMeshCenter b.side j ∈ torusMeshCell b.side i.val := hParent q i
    have hChild : torusMeshCenter b.side j ∈ torusTrimmedMeshCell b.side j 0 := by
      rw [show torusTrimmedMeshCell b.side j 0 = torusMeshCell b.side j from by
        ext x; simp [torusTrimmedMeshCell, torusMeshCell, torusTrimmedMeshInterval, torusMeshInterval]]
      exact sparseMeshCenter_mem b.side (Nat.mul_pos hn hN) j
    have hHome : shiftedMeshParent hN j = i.val := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell b.side hn hne)
        (sparseProbeCore_subset_coarseCell b.side hn hN j le_rfl hChild) hCenter
    exact hHome ▸ sparseProbeCore_subset_coarseCell b.side hn hN j (by norm_num : (0 : ℝ) ≤ 3 / 8)
  · obtain ⟨grid, hGrid, hWidth, hWidth', hOcc⟩ := hOcc
    let : NeZero grid := ⟨hGrid.ne'⟩
    let c (i : C) := torusMeshCenter b.side i.val
    have hSeparated : Pairwise fun i j : C ↦ 2 * torusMeshWidth b.side grid <
        torusDistance b.side (c i) (c j) := by
      intro i j hij
      exact (show 2 * torusMeshWidth b.side grid < 30 * H by linarith only [hWidth', hHlo, hK₀]).trans_le (hSep hij)
    have hCount : (S.card : ℝ) = (C.card : ℝ) * (fiber : ℝ) := by
      have h := Fintype.card_congr e
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h
      exact_mod_cast h.symm.trans (Nat.mul_comm fiber C.card)
    have hFib := warmQuarter_balancedFiber_card_le hN hBase V hV hR hSize hC.choose
    rw [hFiber ⟨hC.choose, hC.choose_spec⟩] at hFib
    have hPow : R ^ ζ ≤ R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hζ
    have hCard : (S.card : ℝ) ≤ (C.card : ℝ) * ((base : ℝ) ^ 3 * 216) * (K / r) ^ (1 : ℝ) := by
      rw [hCount, Real.rpow_one]
      have h₁ := mul_le_mul_of_nonneg_left hPow (show 0 ≤ (base : ℝ) ^ 3 * 54 by positivity)
      have h₂ : (fiber : ℝ) ≤ ((base : ℝ) ^ 3 * 54) * R := hFib.trans (by simpa only [mul_assoc] using h₁)
      refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg C.card)).trans_eq ?_
      dsimp only [R]
      ring
    have hC₁ : (1 : ℝ) ≤ C.card := by exact_mod_cast hC.card_pos
    have hCost := warmQuarter_fieldCost_le_coarseEnergy_of_balanced b τ (Nat.mul_pos hn hN) S
      hGain hGain₁ (le_refl (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ (base : ℝ) ^ 3 * 216)
      hK hC₁ hFine hβ₀ hβ hDensity hCard
    have hCap' := hCap b v τ hZ (Nat.mul_pos hn hN) S hK hβ hβK hSide hWidth hWidth'
      v.scatteringLength_pos huK hGain hμ hμK hSupport c hSeparated
      (by simpa only [energy, Fintype.card_coe, one_mul] using hCost) hOcc
    exact WarmQuarterWideDensityCaps.mono_reach b v τ S c (by linarith only [hHhi]) hCap'

set_option maxHeartbeats 2000000 in
/-- The actual rounded coarse references have a uniform six-width cap
whose constant is chosen before the gain and the arm. -/
theorem exists_eventually_warmQuarterBalancedReferenceCaps_of_occupancy
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ mass : ℝ} (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ gain : ℝ, 0 ≤ gain → gain ≤ 1 →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        let b := scaledBox (hρ i) box
        let w := v.densityDilation (hρ i)
        let τ := densityDilationTemperature (hρ i) (T i)
        let K := densityDilationHealingLength v (hρ i)
        let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
        ∀ mesh : RoundedCondensateMesh (base : ℝ) (4 * K) nominal b.side.val,
          let m := mesh.siteCount
          let r := torusMeshWidth b.side m
          let n := base ^ mesh.coarseLevel
          let N := base ^ mesh.fineLevel
          let H := torusMeshWidth b.side n
          ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n N (4 * K / r) ζ V →
          ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
          let S := subperiodWitnessSites V hValid
          ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ, ∃ sites : C × Fin fiber ↪ Child m,
            Finset.univ.map sites = S ∧
            (∀ i q, torusTrimmedMeshCell b.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell b.side i.val) ∧
            Pairwise (fun i j : C ↦ 30 * H ≤
              torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) ∧
            WarmQuarterWideDensityCaps b w τ S gain μ (6 * H)
              (fun i : C ↦ torusMeshCenter b.side i.val) A := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2
  let M := 108 / rescaledKineticCoefficient
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := half_pos hβ
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  obtain ⟨A, hA, hCap⟩ :=
    exists_warmQuarterBalancedReferenceCaps_of_occupancy hBase (M := M) hβ₀ hMass
  refine ⟨A, hA, ?_⟩
  intro gain hGain hGain₁ hOcc
  have hNative := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  unfold EventuallyColdRoundedWitnesses at hOcc
  filter_upwards [hOcc] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt (half_lt_self hβ),
    hNative.eventually_lt_const (show β < 2 * β by linarith only [hβ]),
    hHealing.eventually_ge_atTop (1 : ℝ), hHealing.eventually_ge_atTop (Real.sqrt (2 * β)),
    hHealing.eventually_ge_atTop ((base : ℝ) * nominal), hPart, hFree]
    with i hiOcc hiβ hiβMax hiHealing hiβHealing hiScale hiPart hiFree
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop
    (4 * densityDilationHealingLength v (hρ i))
  filter_upwards [hiOcc, hDensity, hSide, hiPart, hiFree] with box hbOcc hbDensity hbSide hbPart hbFree
  intro b w τ K μ mesh m r n N H V hV hValid S
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH : torusMeshWidth b.side n = mesh.coarseSide := by
    change b.side.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  have hFine : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hSupport (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have huK : w.scatteringLength * K ^ 2 = 1 := by
    have hu' := w.scatteringLength_pos
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu'.le, mul_inv_cancel₀ hu'.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM w.scatteringLength_pos.le
  have hμK : μ * K ^ 2 ≤ M := by
    change (M * w.scatteringLength) * K ^ 2 ≤ M
    rw [mul_assoc, huK, mul_one]
  have hβK : τ.val⁻¹ ≤ K ^ 2 := hiβMax.le.trans
    (by simpa only [Real.sq_sqrt (show 0 ≤ 2 * β by positivity)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hiβHealing 2)
  exact hCap b w τ hZ hMesh (pow_pos hBase _) (pow_pos hBase _) hGain hGain₁ hiHealing
    hiβ.le hβK hbSide huK hμ hμK hζ (show b.density ≤ 2 from hbDensity.le)
    (hH.symm ▸ mesh.coarseSide_mem.1) (hH.symm ▸ mesh.coarseSide_mem.2.le) hFine hSupport
    V hV hValid (hbOcc mesh V hV hValid)

end
end BoseEinstein
