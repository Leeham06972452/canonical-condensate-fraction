import BoseEinstein.CanonicalPhysicalWeylInputs
import BoseEinstein.CanonicalExchangeWeightedOccupancy
import BoseEinstein.LocalStateTranslationGrid
import BoseEinstein.LocalNumberTailFreeEnergy
import BoseEinstein.CartesianCutExponentialBranch

/-! # Uniform integrability of the actual canonical sharp-cut particle number -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology
open private canonicalBoundedForm canonicalBoundedForm_wave from BoseEinstein.CanonicalBoundedTranslationCovariance
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

noncomputable section

/-- The actual Gibbs trace and the spectral position law coincide for
both canonical interactions. -/
theorem canonicalPhysicalSectorTrial_exchangePositionMeasure (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalPhysicalSectorTrial b v T hZ).exchangePositionMeasure = canonicalHalfPositionMeasure b v T := by
  cases v with
  | bounded w =>
    rw [canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure]
    change spectralSpatialMeasure (gibbsEnergyWeight (boundedEigenenergy b w) T)
      (fun i ↦ (formEmbedding b (.bounded w) (canonicalBoundedForm b w i)).val) = _
    simp only [canonicalBoundedForm_wave]
    rfl
  | hardSphere a =>
    rw [canonicalHalfPositionMeasure_hardSphere_eq_spectralSpatialMeasure b a T hZ]
    change spectralSpatialMeasure (gibbsEnergyWeight (hardSphereEigenenergy b a) T)
      (fun i ↦ (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val) = _
    have hWave (i : HardSphereEigenIndex b a) :
        (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val = (hardSphereEigenvector b a i).val :=
      congrArg (fun x : HardSphereL2 b a ↦ x.val.val) (hardSphereFormEmbedding_hardSphereEigenform b a i)
    simp only [hWave]
    rfl

theorem SectorSpectralTrial.asFockTrial_localNumberTailMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (Q : Set (Torus b.side)) (M : ℕ) :
    s.asFockTrial.localNumberTailMean Q M = s.localNumberTailMean Q M := by
  rw [FockSpectralTrial.localNumberTailMean, tsum_eq_single b.particles]
  · simp [FockSpectralTrial.weightedSectorObservable]
  · intro n hn
    simp [FockSpectralTrial.weightedSectorObservable, hn]

/-- The exact local number-tail mean of the actual fixed-sector canonical
state is its Fock spectral position tail. -/
theorem integral_canonicalTerminalNumberLaw_numberTail_eq_fockTail
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (M : ℕ) :
    (∫ n, numberTail M n ∂canonicalTerminalNumberLaw b v T Q) =
      (canonicalPhysicalSectorTrial b v T hZ).asFockTrial.localNumberTailMean Q M := by
  rw [canonicalTerminalNumberLaw, integral_map (measurable_localNumber hQ).aemeasurable
    (measurable_numberTail M).aestronglyMeasurable, ← canonicalPhysicalSectorTrial_exchangePositionMeasure b v T hZ,
    (canonicalPhysicalSectorTrial b v T hZ).integral_exchangePositionMeasure_numberTail hQ,
    SectorSpectralTrial.asFockTrial_localNumberTailMean]

theorem canonicalPhysicalSectorTrial_cellCounts (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalPhysicalSectorTrial b v T hZ).asFockTrial.translationInvariantCellCounts := by
  let s := canonicalPhysicalSectorTrial b v T hZ
  apply s.asFockTrial.translationInvariantCellCounts_of_spatialMeans
  have hSpatial : s.translationInvariantSpatialMeans := by
    cases v with
    | bounded w =>
      exact (canonicalBoundedSectorTrial b w T).translationInvariantSpatialMeans_of_waveCovariance
        (canonicalBoundedSectorTrial_waveCovariance b w T)
    | hardSphere a =>
      exact (canonicalHardSphereSectorTrial b a T hZ).translationInvariantSpatialMeans_of_waveCovariance
        (canonicalHardSphereSectorTrial_waveCovariance b a T hZ)
  intro n hn
  have he : n = b.particles := by by_contra hne; simp [hne] at hn
  subst n
  simpa only [s.asFockTrial_sector] using hSpatial

private theorem exists_eventually_fockTail_of_gridDensity {ι : Type*} {l : Filter ι}
    (L : ι → SideLength) (v : ι → Interaction) (s : ∀ i, FockSpectralTrial (L i) (v i))
    (hInv : ∀ i, (s i).translationInvariantCellCounts) (a : Fin 3 → ℝ) {A : ℝ} (hA : 0 < A)
    (hLocal : ∀ᶠ i in l, localHalfOpenCube a A ⊆ localHalfOpenCube 0 (L i).val)
    {C : ℝ} (hC : 0 ≤ C)
    (hDensity : ∀ w > 0, w < 1 → ∀ᶠ i in l, ∃ (base : Fin 3 → ℝ) (m : ℕ),
      0 < m ∧ (L i).val ≤ 2 * w * (m : ℝ) ∧
      (∀ k : Fin 3 → Fin m, localHalfOpenCube (localGridOrigin base w (localSubdivisionIndex m k)) w ⊆
        localHalfOpenCube 0 (L i).val) ∧
      (s i).localGridMultipleCountMean base w (localSubdivisionFinset m) ≤ (C * w ^ 2) * (L i).val ^ 3) :
    ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l,
      (s i).localNumberTailMean (localTorusPositionLift (L i) ⁻¹' localHalfOpenCube a A) M < ε := by
  intro ε hε
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt A
  let p (j : ℕ) := j + p₀
  have hp (j : ℕ) : A < (p j : ℝ) := hp₀.trans_le (by exact_mod_cast (show p₀ ≤ p j by dsimp [p]; omega))
  let w (j : ℕ) := A / (p j : ℝ)
  have hw (j : ℕ) : 0 < w j := div_pos hA (hA.trans (hp j))
  have hw₁ (j : ℕ) : w j < 1 := (div_lt_one (hA.trans (hp j))).2 (hp j)
  have hzero : Tendsto w atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat p₀)
  let bound (j : ℕ) := 16 * (C * w j ^ 2) * A ^ 3
  have hBound : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using (((tendsto_const_nhds (x := (16 : ℝ))).mul
      ((tendsto_const_nhds (x := C)).mul (hzero.pow 2))).mul (tendsto_const_nhds (x := A ^ 3)))
  obtain ⟨j, hj⟩ := (hBound.eventually_lt_const hε).exists
  refine ⟨2 * (p j) ^ 3, ?_⟩
  have hSide : w j * (p j : ℝ) = A := div_mul_cancel₀ _ (hA.trans (hp j)).ne'
  filter_upwards [hLocal, hDensity (w j) (hw j) (hw₁ j)] with i hi h
  obtain ⟨base, m, hm, hSize, hGrid, hCount⟩ := h
  let _ : NeZero m := ⟨hm.ne'⟩
  have hh := (s i).localNumberTailMean_le_of_gridDensity (hInv i) a base (hw j) (p j) m
    (hSide.symm ▸ hi) hGrid hSize (mul_nonneg hC (sq_nonneg _)) hCount (M := 2 * (p j) ^ 3) le_rfl
  exact (by simpa only [hSide] using hh : _ ≤ bound j).trans_lt hj

/-- The local number-tail estimate along any filter of large boxes, with
the physical comparison profile and the extensive entropy and pair budgets. -/
theorem exists_eventually_fockTail_of_dilute_defect {ι : Type*} {l : Filter ι}
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {β₀ K : ℝ} (hβ₀ : 0 < β₀) (hK : 0 ≤ K)
    (L : ι → SideLength) (v : ι → Interaction) (s : ∀ i, FockSpectralTrial (L i) (v i))
    (u β mass : ι → ℝ) (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hu : Tendsto u l (𝓝 0))
    (hData : ∀ᶠ i in l, 0 < u i ∧ β₀ ≤ β i ∧ 0 < mass i ∧
      LocalTorusComparisonProfile (v i) f (u i) R₀ ∧ Summable (s i).weightedSectorEnergy ∧
      (s i).massiveReferenceDefect (β i) (mass i) ≤ K * (u i * (L i).val ^ 3) ∧
      (s i).pairEnergyMean ≤ K * (u i * (L i).val ^ 3))
    (hInv : ∀ i, (s i).translationInvariantCellCounts) (a : Fin 3 → ℝ) {A : ℝ} (hA : 0 < A)
    (hLocal : ∀ᶠ i in l, localHalfOpenCube a A ⊆ localHalfOpenCube 0 (L i).val) :
    ∀ ε > (0 : ℝ), ∃ cutoff : ℕ, ∀ᶠ i in l,
      (s i).localNumberTailMean (localTorusPositionLift (L i) ⁻¹' localHalfOpenCube a A) cutoff < ε := by
  obtain ⟨C, u₀, hC, hu₀, hDensity⟩ :=
    exists_localTorusMultipleGrid_fockSpectral_density_bound f hf hf₀ hM hSupp hPos hβ₀ hK
  apply exists_eventually_fockTail_of_gridDensity L v s hInv a hA hLocal hC
  intro w hw hw₁
  have hRad : ∀ᶠ i in l, u i * R₀ < w / 2 := by
    have hh : Tendsto (fun i ↦ u i * R₀) l (𝓝 0) := by simpa only [zero_mul] using hu.mul_const R₀
    exact hh.eventually_lt_const (half_pos hw)
  have hCube (o : Fin 3 → ℝ) : localHalfOpenCube o w ⊆ localGridEnlargedCube o w := by
    intro x hx j hj
    have hh := hx j hj
    change o j ≤ x j ∧ x j < o j + w at hh
    change o j - 3 * w ≤ x j ∧ x j ≤ o j + 3 * w
    exact ⟨by linarith only [hh.1, hw.le], by linarith only [hh.2, hw.le]⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (14 * w), hu.eventually_lt_const hu₀,
    hu.eventually_lt_const hw, hRad, hData] with i hUnit hLarge hSmall hMesh hSupport hSpec
  obtain ⟨hPositive, hBeta, hMass, hProfile, hEnergy, hDefect, hPair⟩ := hSpec
  obtain ⟨m, hm, hSize, hGrid⟩ := exists_localTorusGrid_packing (L i) hw hLarge
  let base : Fin 3 → ℝ := fun _ ↦ 3 * w
  let I := localSubdivisionFinset m
  have hFit : ∀ k ∈ I, localGridEnlargedCube (localGridOrigin base w k) w ⊆ localHalfOpenCube 0 (L i).val := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hk
    exact hGrid j
  refine ⟨base, m, hm, hSize, fun k ↦ (hCube _).trans (hGrid k), ?_⟩
  exact hDensity (L i) base I hUnit hw hw₁.le hPositive hSmall.le hMesh.le hSupport.le hBeta hMass hFit
    (v i) hProfile (s i) hEnergy hDefect
    (((s i).localGridPairEnergyMean_le_pairEnergyMean hEnergy base w I).trans hPair)

private theorem exists_densityDilation_countProfile (v : Interaction) :
    ∃ (f : ℝ → ℝ) (M R₀ : ℝ), Measurable f ∧ (∀ r, 0 ≤ f r) ∧ (∀ r, ‖f r‖ ≤ M) ∧
      (∀ r, R₀ < r → f r = 0) ∧ (0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ), LocalTorusComparisonProfile (v.densityDilation hρ) f (ρ ^ (1/3 : ℝ)) R₀ := by
  cases v with
  | bounded w =>
    obtain ⟨M, hM⟩ := w.radialValue_norm_bounded
    refine ⟨w.radialValue, M, w.range, w.measurable_radialValue, w.radialValue_nonnegative, hM,
      fun _ h ↦ w.radialValue_eq_zero_of_range_lt h, w.integral_cartesian_radialValue_pos, ?_⟩
    intro ρ hρ z
    let s := densityDilationScale hρ
    have hS : s.val = ρ ^ (1/3 : ℝ) := by
      change (ρ ^ (-(1/3 : ℝ)))⁻¹ = _
      rw [Real.rpow_neg hρ.le, inv_inv]
    change (s.val ^ 2)⁻¹ * w.value (s.val⁻¹ • (WithLp.toLp 2 z : Position)) = _
    simp only [← hS, ← w.radialValue_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr s.property.le), positionNorm_eq_displacement,
      inv_mul_eq_div]
  | hardSphere a =>
    let w := boundedStepRepulsion (a.val / 2) 1 (half_pos a.property) one_pos
    obtain ⟨M, hM⟩ := w.radialValue_norm_bounded
    refine ⟨w.radialValue, M, a.val / 2, w.measurable_radialValue, w.radialValue_nonnegative, hM,
      fun _ h ↦ w.radialValue_eq_zero_of_range_lt h, w.integral_cartesian_radialValue_pos, ?_⟩
    intro ρ hρ
    let s := densityDilationScale hρ
    have hS : s.val = ρ ^ (1/3 : ℝ) := by
      change (ρ ^ (-(1/3 : ℝ)))⁻¹ = _
      rw [Real.rpow_neg hρ.le, inv_inv]
    change ρ ^ (1/3 : ℝ) * (a.val / 2) ≤ s.val * a.val
    rw [← hS]
    exact mul_le_mul_of_nonneg_left (half_le_self a.property.le) s.property.le

/-- The sharp canonical upper bound supplies uniform integrability of the
physical local count along any selection of boxes in the successive limit.
The reference inverse temperature may converge to a finite value or diverge. -/
theorem canonicalPhysicalCountTail_from_original_upper
    {ι κ : Type*} {dilute : Filter ι} {l : Filter κ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) dilute (𝓝 b₀))
    (hb₀ : b₀ < 1) (γ : κ → ι × Box) (hγ : Tendsto γ l (volumeThenDilute dilute ρ))
    (A : SideLength) :
    let i (j : κ) := (γ j).1
    let B (j : κ) := scaledBox (hρ (i j)) (γ j).2
    let w (j : κ) := v.densityDilation (hρ (i j))
    let τ (j : κ) := densityDilationTemperature (hρ (i j)) (T (i j))
    (∀ j, 0 < interactionPartitionFunction (B j) (w j) (τ j)) →
    ∀ ε > (0 : ℝ), ∃ cutoff : ℕ, ∀ᶠ j in l,
      (∫ n, numberTail cutoff n ∂canonicalTerminalNumberLaw (B j) (w j) (τ j)
        (localTorusPositionLift (B j).side ⁻¹' localHalfOpenCube 0 A.val)) < ε := by
  intro i B w τ hZ
  let s (j : κ) := canonicalPhysicalSectorTrial (B j) (w j) (τ j) (hZ j)
  let δ (j : κ) := (ρ (i j)) ^ (1/3 : ℝ)
  let u (j : κ) := δ j * v.scatteringLength
  let m (j : κ) := (u j) ^ (5/4 : ℝ)
  let β (j : κ) := scaledInverseTemperature (ρ (i j)) (T (i j))
  have hScale (j : κ) : 0 < δ j := Real.rpow_pos_of_pos (hρ (i j)) _
  have hScale₀ : Tendsto δ l (𝓝 0) := by
    have hρ' := hρ₀.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ'
    change Tendsto δ l (𝓝 ((0 : ℝ) ^ (1 / 3 : ℝ))) at hPow
    simpa only [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hPow
  have hBox : Tendsto (fun j ↦ (B j).side.val) l atTop :=
    (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hLocal : ∀ᶠ j in l, localHalfOpenCube 0 A.val ⊆ localHalfOpenCube 0 (B j).side.val :=
    (hBox.eventually_ge_atTop A.val).mono fun _ hj ↦ localHalfOpenCube_subset_of_le hj
  obtain ⟨f, M, R₀, hf, hf₀, hM, hSupp, hPos, hProfile⟩ := exists_densityDilation_countProfile v
  obtain ⟨C, hC, hBudget⟩ := (canonicalPhysicalWeyl_inputs_from_original_upper v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ hZ).2.1
  let c := rescaledKineticCoefficient
  let K := (C * v.scatteringLength) * max 1 c⁻¹
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC.le v.scatteringLength_pos.le)
    (zero_le_one.trans (le_max_left _ _))
  have hFull : ∀ᶠ j in l, 0 < δ j ∧ β₀ ≤ β j ∧ 0 < m j ∧ LocalTorusComparisonProfile (w j) f (δ j) R₀ ∧
      Summable (s j).asFockTrial.weightedSectorEnergy ∧
      (s j).asFockTrial.massiveReferenceDefect (β j) (m j) ≤ K * (δ j * (B j).side.val ^ 3) ∧
      (s j).asFockTrial.pairEnergyMean ≤ K * (δ j * (B j).side.val ^ 3) := by
    filter_upwards [hBudget, hγ.eventually (eventually_canonicalPhysicalWeyl_freeEnergy_inputs v ρ hρ T hρ₀ hβ₀ hβ hb hb₀)]
      with j hJ hFree
    have hE := (s j).asFockTrial_weightedSectorEnergy_summable
    have hMpos : 0 < m j := Real.rpow_pos_of_pos (mul_pos (hScale j) v.scatteringLength_pos) _
    obtain ⟨hRef₀, hPair₀, hJ⟩ := hJ
    change (s j).asFockTrial.massiveReferenceDefect (β j) (m j) + (s j).asFockTrial.rescaledEnergyAboveKinetic ≤
      C * u j * (B j).volume at hJ
    have hRef : (s j).asFockTrial.massiveReferenceDefect (β j) (m j) ≤ C * u j * (B j).volume :=
      (le_add_of_nonneg_right hPair₀).trans hJ
    have hPair : c * (s j).asFockTrial.pairEnergyMean ≤ C * u j * (B j).volume := by
      have h := (le_add_of_nonneg_left hRef₀).trans hJ
      rwa [(s j).asFockTrial.rescaledEnergyAboveKinetic_eq_pairEnergyMean hE] at h
    refine ⟨hScale j, hFree.1, hMpos, hProfile (hρ (i j)), hE, ?_, ?_⟩
    · refine hRef.trans ?_
      have hK' := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) c⁻¹)
        (mul_nonneg (mul_nonneg hC.le v.scatteringLength_pos.le)
          (mul_nonneg (hScale j).le (B j).volume_pos.le))
      dsimp only [u, K, Box.volume] at hK' ⊢
      nlinarith only [hK']
    · refine ((le_div_iff₀ rescaledKineticCoefficient_pos).mpr (by simpa only [mul_comm] using hPair)).trans ?_
      have hK' := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) c⁻¹)
        (mul_nonneg (mul_nonneg hC.le v.scatteringLength_pos.le)
          (mul_nonneg (hScale j).le (B j).volume_pos.le))
      change (B j).volume * (C * u j) / c ≤ K * (δ j * (B j).volume)
      calc
        _ = (C * v.scatteringLength * (δ j * (B j).volume)) * c⁻¹ := by rw [div_eq_mul_inv]; unfold u; ring
        _ ≤ _ := hK'.trans_eq (by unfold K; ring)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_eventually_fockTail_of_dilute_defect f hf hf₀ hM hSupp hPos hβ₀ hK
    (fun j ↦ (B j).side) w (fun j ↦ (s j).asFockTrial) δ β m hBox hScale₀ hFull
    (fun j ↦ canonicalPhysicalSectorTrial_cellCounts (B j) (w j) (τ j) (hZ j)) 0 A.property hLocal ε hε
  exact ⟨N, hN.mono fun j hj ↦ by
    rw [integral_canonicalTerminalNumberLaw_numberTail_eq_fockTail _ _ _ (hZ j)
      ((measurePreserving_localTorusPositionLift (B j).side).measurable (measurableSet_localHalfOpenCube 0 A.val))]
    exact hj⟩

end
end BoseEinstein
