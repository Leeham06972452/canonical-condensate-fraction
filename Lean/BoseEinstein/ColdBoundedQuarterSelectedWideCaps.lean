import BoseEinstein.ColdBoundedQuarterNativeWideCaps
import BoseEinstein.WarmSelectedRoundedWitness

/-! The cold bounded density cap on the same selected coarse chart family. -/
namespace BoseEinstein

open Filter Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical Topology
noncomputable section

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh
open private torusTrimmedMeshInterval torusMeshInterval from BoseEinstein.TorusUniformMesh

set_option maxHeartbeats 2700000 in
/-- The exact separated layout also records its bounded number of fine probes
per represented coarse chart, even at a chosen large coarse scale. -/
theorem exists_coldQuarterSelectedLayout_with_card (L : SideLength)
    {m n N count : ℕ} (hMesh : m = n * N) (hn : 0 < n) (hN : 0 < N) (hCount : 0 < count)
    {K ζ : ℝ} (hK : 0 < K) (hHhi : torusMeshWidth L n ≤ (count : ℝ) * (4 * K))
    (hrK : torusMeshWidth L m ≤ K) (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L m) ζ V) (hζ : ζ ≤ 1)
    (hValid : ∀ x ∈ V, ∀ j, x j < m) :
    let S := subperiodWitnessSites V hValid
    ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ, ∃ sites : C × Fin fiber ↪ Child m,
      Finset.univ.map sites = S ∧
      (∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) ∧
      (Pairwise fun i j : C ↦ 30 * torusMeshWidth L n ≤ torusDistance L (torusMeshCenter L i.val) (torusMeshCenter L j.val)) ∧
      (S.card : ℝ) ≤ (Fintype.card C : ℝ) * ((count : ℝ) ^ 3 * 216) * (K / torusMeshWidth L m) ^ (1 : ℝ) := by
  subst m
  intro S
  let r := torusMeshWidth L (n * N)
  let H := torusMeshWidth L n
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr (Nat.mul_pos hn hN))
  have hHr : H = r * N := by
    dsimp only [H, r]
    dsimp only [torusMeshWidth]
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne', show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
  let R := 4 * K / r
  have hR : 1 ≤ R := (one_le_div hr).mpr (by linarith only [hrK, hK])
  have hSize : (N : ℝ) ≤ (count : ℝ) * R := by
    dsimp only [R]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm (N : ℝ) r, ← hHr]
    exact hHhi
  obtain ⟨C, hC, fiber, e, hSep, hParent, hFiber⟩ :=
    exists_warmQuarterBalancedBathLayout L hn hN V hV hValid
  let f : C × Fin fiber ≃ S := (Equiv.prodComm _ _).trans e
  let sites := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hSites : Finset.univ.map sites = S := by
    ext site
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).property,
      fun hj ↦ ⟨f.symm ⟨site, hj⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩⟩
  have hHome (i : C) (q : Fin fiber) : torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val := by
    let j := sites (i, q)
    have hCenter : torusMeshCenter L j ∈ torusMeshCell L i.val := hParent q i
    have hChild : torusMeshCenter L j ∈ torusTrimmedMeshCell L j 0 := by
      rw [show torusTrimmedMeshCell L j 0 = torusMeshCell L j from by
        ext x; simp [torusTrimmedMeshCell, torusMeshCell, torusTrimmedMeshInterval, torusMeshInterval]]
      exact sparseMeshCenter_mem L (Nat.mul_pos hn hN) j
    have hHome : shiftedMeshParent hN j = i.val := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_torusMeshCell L hn hne)
        (sparseProbeCore_subset_coarseCell L hn hN j le_rfl hChild) hCenter
    exact hHome ▸ sparseProbeCore_subset_coarseCell L hn hN j (by norm_num : (0 : ℝ) ≤ 3 / 8)
  have hSCard : (S.card : ℝ) = (C.card : ℝ) * (fiber : ℝ) := by
    have he := Fintype.card_congr f
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at he
    exact_mod_cast he.symm
  have hFib := warmQuarter_balancedFiber_card_le hN hCount V hV hR hSize hC.choose
  rw [hFiber ⟨hC.choose, hC.choose_spec⟩] at hFib
  have hPow : R ^ ζ ≤ R := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hζ
  have hCard : (S.card : ℝ) ≤ (Fintype.card C : ℝ) * ((count : ℝ) ^ 3 * 216) * (K / r) ^ (1 : ℝ) := by
    rw [hSCard, Fintype.card_coe, Real.rpow_one]
    have h₂ : (fiber : ℝ) ≤ ((count : ℝ) ^ 3 * 54) * R := hFib.trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPow (show 0 ≤ (count : ℝ) ^ 3 * 54 by positivity))
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg C.card)).trans_eq ?_
    dsimp only [R]
    ring
  exact ⟨C, hC, fiber, sites, hSites, hHome, hSep, hCard⟩

set_option maxHeartbeats 3500000 in
/-- For any fixed large coarse rounding, the original balanced sites admit
their exact separated layout and the uniform cap at six physical widths. -/
theorem exists_eventually_coldBoundedQuarterSelectedWideCaps
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ coarseMultiplier : ℝ} (hζ : ζ ≤ 1) (hMultiplier : 4 ≤ coarseMultiplier) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := a.canonicalDilation (densityDilationScale (hρ i))
        (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength (.bounded a) (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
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
          (Pairwise fun i j : C ↦ 30 * H ≤ torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side j.val)) ∧
          ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
            BoundedQuarterWideDensityCaps b w τ S ε μ (6 * H) (fun i : C ↦ torusMeshCenter b.side i.val) A := by
  let upper := coarseMultiplier * (base : ℝ)
  let count := ⌈upper / 4⌉₊
  have hUpper : 0 < upper := mul_pos (zero_lt_four.trans_le hMultiplier) (Nat.cast_pos.mpr hBase)
  have hCount : 0 < count := Nat.ceil_pos.mpr (div_pos hUpper (by norm_num))
  let B := (count : ℝ) ^ 3 * 216
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨A, hA, hCap⟩ := exists_eventually_coldBoundedQuarterWideDensityCaps a ρ T hρ hρ₀ hCold
    (6 * upper) hB (ζ := 1) le_rfl
  refine ⟨A, hA, Eventually.of_forall (fun nominal ↦ ?_)⟩
  have hHealing := tendsto_densityDilationHealingLength (.bounded a) ρ hρ (hρ₀.mono_right nhdsWithin_le_nhds)
  filter_upwards [hCap, hHealing.eventually_ge_atTop ((base : ℝ) * nominal)] with i hiCap hiK
  filter_upwards [hiCap] with box hBox
  intro b w τ K μ mesh m r n N H V hV hValid S
  have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos_of_pos w.scatteringLength_pos)
  have hn : 0 < n := pow_pos hBase _
  have hN : 0 < N := pow_pos hBase _
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hHeq : H = mesh.coarseSide := by
    change b.side.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  have hHlo : 4 * K ≤ H := (mul_le_mul_of_nonneg_right hMultiplier hK.le).trans (hHeq ▸ mesh.coarseSide_mem.1)
  have hHhi : H ≤ upper * K := by
    rw [hHeq]
    exact mesh.coarseSide_mem.2.le.trans_eq (by dsimp only [upper]; ring)
  have hrK : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiK
  have hHhi' : H ≤ (count : ℝ) * (4 * K) := hHhi.trans (by
    have h := Nat.le_ceil (upper / 4)
    nlinarith only [h, hK])
  obtain ⟨C, hC, fiber, sites, hSites, hHome, hSep, hCard⟩ :=
    exists_coldQuarterSelectedLayout_with_card b.side (m := m) (n := n) (N := N) hMesh hn hN hCount hK
      hHhi' hrK V hV hζ hValid
  refine ⟨C, hC, fiber, sites, hSites, hHome, hSep, ?_⟩
  intro ε hε hε₁
  let : Nonempty C := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have hSep' : Pairwise (fun i j : C ↦ 4 * K < torusDistance b.side (torusMeshCenter b.side i.val)
      (torusMeshCenter b.side j.val)) := fun i j hij ↦
    (show 4 * K < 30 * H by linarith only [hHlo, hK]).trans_le (hSep hij)
  exact (hBox (mesh.siteCount_pos hBase) hrK S hε hε₁ (fun i : C ↦ torusMeshCenter b.side i.val) hSep' hCard).mono_distance
    (by linarith only [hHhi])

end
end BoseEinstein
