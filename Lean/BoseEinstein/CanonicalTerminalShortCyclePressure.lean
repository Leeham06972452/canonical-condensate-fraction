import BoseEinstein.CanonicalTerminalShortCycleEntropy
import BoseEinstein.LongProbeIdealGrandPartition

/-! # Normalization of the massive ideal comparison in the density scale -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

open private sum_bathLoopMass from BoseEinstein.LongPathLowerBoundCycleDeletion
open private fieldPermutationMass_le_free fieldPermutationMass from BoseEinstein.LongProbePhysicalNumberRatio
open private tendsto_diluteContactRadius from BoseEinstein.IdealAnnulusInteractingPressure

/-- The original canonical sector contributes at most its free-sector
mass to the massive ideal grand partition. -/
theorem canonicalTerminalPoissonNormalization_nonneg (b : Box) (v : Interaction) (T : Temperature)
    {mass : ℝ} (hm : 0 < mass) (hZ : 0 < interactionPartitionFunction b v T) (k : ℕ) :
    0 ≤ Real.log (longProbe_idealMassivePartition b T mass k).toReal + mass * b.particles -
      Real.log (interactionPartitionFunction b v T) := by
  have hSame : b.withParticles b.particles = b := by cases b; rfl
  have hZ' : ENNReal.ofReal (interactionPartitionFunction b v T) ≤ longProbe_freeSectorPartition b T b.particles := by
    unfold longProbe_freeSectorPartition
    calc
      _ = (b.particles.factorial : ℝ≥0∞)⁻¹ * ∑ σ, fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ univ := by
        rw [sum_bathLoopMass, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum fun σ _ ↦ by
        have h := fieldPermutationMass_le_free b v T ∅ (le_refl (0 : ℝ)) σ
        simpa only [fieldPermutationMass, longProbe_pathFieldWeight, neg_zero, zero_mul, Real.exp_zero,
          ENNReal.ofReal_one, lintegral_const, one_mul, hSame] using h)
  have hMass : ENNReal.ofReal (Real.exp (-mass * b.particles)) * ENNReal.ofReal (interactionPartitionFunction b v T) ≤
      longProbe_idealMassivePartition b T mass k := by
    rw [longProbe_idealMassivePartition_eq_sectorSum]
    exact (mul_le_mul' le_rfl hZ').trans (ENNReal.le_tsum (f := fun j : ℕ ↦
      ENNReal.ofReal (Real.exp (-mass * j)) * longProbe_freeSectorPartition b T j) b.particles)
  have hReal := ENNReal.toReal_mono (longProbe_idealMassivePartition_ne_top b T hm k) hMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hZ.le] at hReal
  have hLog := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) hReal
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hLog
  linarith only [hLog]

/-- Density units leave the massive *per-mode* fugacity unchanged. -/
theorem massiveIdealLogPartition_scaledBox_eq_physical (b : Box) (T : Temperature)
    {ρ : ℝ} (hρ : 0 < ρ) (mass : ℝ) :
    massiveIdealLogPartition (scaledBox hρ b).side (scaledInverseTemperature ρ T)
        (mass / scaledInverseTemperature ρ T) =
      massiveIdealLogPartition b.side (4 * Real.pi / T.val) (mass / (4 * Real.pi / T.val)) := by
  unfold massiveIdealLogPartition
  congr 1
  apply tsum_congr
  intro mode
  unfold massiveIdealModeWeight idealModeGap
  rw [momentumNorm_scaledBox hρ b]
  congr 3
  have hℓ := densityLength_pos hρ
  have hβ := scaledInverseTemperature_pos hρ T
  have hπ : 4 * Real.pi ≠ 0 := by positivity
  unfold scaledInverseTemperature rescaledKineticCoefficient
  field_simp [hℓ.ne', T.property.ne', hπ]

/-- The finite positive thermal pressure ensures a positive canonical
partition in the physical thermodynamic and dilute filters. -/
theorem eventually_positive_canonicalPartition_of_finiteThermalPressure
    {ι : Type*} {dilute : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) (T : ι → Temperature) {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b v (T u) := by
  have hzeta : 0 < zetaFiveHalves := by
    have hSum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 2 : ℝ) < -1))
    exact (Real.rpow_pos_of_pos (by positivity : 0 < (0 : ℕ) + (1 : ℝ)) _).trans_le
      (hSum.le_tsum 0 (fun n _ ↦ Real.rpow_nonneg (by positivity) _))
  have hPressure : 0 < idealContinuumLogPressure β := mul_pos (Real.rpow_pos_of_pos hβ _) hzeta
  have hP : Tendsto (fun u ↦ idealContinuumLogPressure (scaledInverseTemperature (ρ u) (T u)))
      dilute (𝓝 (idealContinuumLogPressure β)) := by
    unfold idealContinuumLogPressure
    exact (hTemp.rpow_const (Or.inl hβ.ne')).mul_const _
  have hL := eventually_interactingLogPartition_ge_idealPressure v ρ hρ hρ₀ T hβ hTemp hThermal
    (idealContinuumLogPressure β / 4) (by positivity)
  filter_upwards [hL, (tendsto_order.1 hP).1 _ (half_lt_self hPressure)] with u hu hp
  filter_upwards [hu] with b hb
  rcases (interactionPartitionFunction_nonneg b v (T u)).eq_or_lt with hz | hz
  · rw [← hz, Real.log_zero, zero_div, zero_add] at hb
    linarith only [hp, hb, hPressure]
  · exact hz

set_option maxHeartbeats 1400000 in
/-- The ideal grand-partition pressure defect per rescaled volume
vanishes when its logarithm has the massive ideal upper bound. The
canonical lower bound is the interacting leading pressure. -/
theorem tendsto_canonicalTerminalPoissonPressureDefect_of_grandPartition
    {ι : Type*} {dilute : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) (T : ι → Temperature) (mass : ι → ℝ)
    (hMass : Tendsto mass dilute (𝓝 0)) (hm : ∀ u, 0 < mass u)
    {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1) (k : ℕ)
    (hZ : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), 0 < interactionPartitionFunction b v (T u))
    (hGrand : ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      Real.log (longProbe_idealMassivePartition b (T u) (mass u) k).toReal ≤
        massiveIdealLogPartition b.side (4 * Real.pi / (T u).val) (mass u / (4 * Real.pi / (T u).val))) :
    Tendsto (fun p : ι × Box ↦
      (Real.log (longProbe_idealMassivePartition p.2 (T p.1) (mass p.1) k).toReal + mass p.1 * p.2.particles -
        Real.log (interactionPartitionFunction p.2 v (T p.1))) / (ρ p.1 * p.2.volume))
      (volumeThenDilute dilute ρ) (𝓝 0) := by
  have hZero : ∀ᶠ p : ι × Box in volumeThenDilute dilute ρ,
      0 ≤ (Real.log (longProbe_idealMassivePartition p.2 (T p.1) (mass p.1) k).toReal + mass p.1 * p.2.particles -
        Real.log (interactionPartitionFunction p.2 v (T p.1))) / (ρ p.1 * p.2.volume) := by
    apply (eventually_volumeThenDilute ρ).mpr
    exact hZ.mono fun u hu ↦ hu.mono fun b hb ↦ div_nonneg
      (canonicalTerminalPoissonNormalization_nonneg b v (T u) (hm u) hb k)
      (mul_nonneg (hρ u).le b.volume_pos.le)
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ hZero.mono fun _ hz ↦ ha.trans_le hz, ?_⟩
  intro ε hε
  apply (eventually_volumeThenDilute ρ).mpr
  have hLower := eventually_interactingLogPartition_ge_idealPressure v ρ hρ hρ₀ T hβ hTemp hThermal
    (ε / 4) (by positivity)
  filter_upwards [hLower, hGrand, (tendsto_order.1 hMass).2 (ε / 8) (by positivity)] with u hL hG hMassSmall
  let β' := scaledInverseTemperature (ρ u) (T u)
  have hβ' := scaledInverseTemperature_pos (hρ u) (T u)
  have hMass' : 0 < mass u / β' := div_pos (hm u) hβ'
  let scale := scaledBox (hρ u)
  have hIdeal := (tendsto_massiveIdealLogPartition_per_volume 1 hβ' hMass').comp (tendsto_scaledBox (hρ u))
  have hIdealBound := (massiveIdealContinuumLogPressure_le hβ' hMass'.le).trans_lt
    (lt_add_of_pos_right (idealContinuumLogPressure β') (by positivity : 0 < ε / 4))
  have hDensity := (tendsto_order.1 ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ u)))).2
    2 one_lt_two
  filter_upwards [hL, hG, hDensity, (tendsto_order.1 hIdeal).2 _ hIdealBound] with b hb hg hd hI
  let V := (scale b).volume
  have hV : V = ρ u * b.volume := (scaledBox_volume (hρ u) b).trans (mul_comm _ _)
  have hVpos : 0 < V := (scale b).volume_pos
  have hSmall : mass u * (b.particles : ℝ) / V ≤ ε / 4 := by
    have h := mul_le_mul hd.le hMassSmall.le (hm u).le (by norm_num : (0 : ℝ) ≤ 2)
    change (b.particles : ℝ) / V * mass u ≤ 2 * (ε / 8) at h
    rw [mul_comm, ← mul_div_assoc] at h
    linarith
  rw [← massiveIdealLogPartition_scaledBox_eq_physical b (T u) (hρ u)] at hg
  have hg' := div_le_div_of_nonneg_right hg hVpos.le
  rw [← hV, sub_div, add_div]
  change idealContinuumLogPressure β' ≤ Real.log (interactionPartitionFunction b v (T u)) / V + ε / 4 at hb
  change massiveIdealLogPartition (scale b).side β' (mass u / β') / V <
    idealContinuumLogPressure β' + ε / 4 at hI
  linarith only [hI, hb, hSmall, hε, hg']

set_option maxHeartbeats 1400000 in
/-- The physical short-cycle count in a rounded terminal cube converges
to the thermal density in the thermodynamic, dilute, and large-cube
order. The finite-volume supporting line bounds the two-cycle removals. -/
theorem eventually_canonicalTerminalShortDensityError_thermal_of_width_lower
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (hρ₀ : Tendsto ρ dilute (𝓝 0))
    (T : ι → Temperature) (μ : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hCube : ∀ s, ∀ᶠ p : ι × Box in volumeThenDilute dilute ρ,
      width s ≤ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
        (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hRate : Tendsto (fun u ↦ (T u).val⁻¹ * μ u) dilute (𝓝 0))
    (hSupport : ∀ M : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b v (T u) - μ u * k ≤ canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T u)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b v (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s) (ρ u) thermal < ε := by
  have hZ := eventually_positive_canonicalPartition_of_finiteThermalPressure v ρ hρ hρ₀ T hβ hTemp hThermal
  obtain ⟨K, hK, hEntropy⟩ := eventually_canonicalShortCycleBath_halfIncrementEntropy v ρ hρ hρ₀ T hβ hTemp hThermal hZ
  have hRange : Tendsto (fun u ↦ confinementRange v / densityLength (ρ u)) dilute (𝓝 0) := by
    simpa only [div_eq_mul_inv] using
      (tendsto_diluteContactRadius hρ hρ₀ (confinementRange_pos v)).mono_right nhdsWithin_le_nhds
  refine eventually_canonicalTerminalShortDensityError_of_physicalCycleComparisons_of_width_lower ρ hρ (fun _ ↦ v) T ρ μ
    m n hm hn site cell w hw hw₁ P width hWidth hβ hK hCube hCutoff hSame hTemp hRange hZ
    (fun k ↦ (hEntropy (k + 1)).mono fun _ h ↦ h.mono fun _ hz ↦ hz.1)
    (fun k ↦ (hEntropy (k + 1)).mono fun _ h ↦ h.mono fun _ hz ↦ hz.2)
    hρ₀ (Eventually.of_forall fun u ↦ (hρ u).le)
    (fun k ↦ Eventually.of_forall fun u ↦ Eventually.of_forall fun b ↦
      longProbe_idealMassivePartition_ne_top b (T u) (hρ u) (k + 1))
    ?_ hRate hSupport
  intro k
  exact tendsto_canonicalTerminalPoissonPressureDefect_of_grandPartition v ρ hρ hρ₀ T ρ hρ₀ hρ hβ hTemp
    hThermal (k + 1) hZ (Eventually.of_forall fun u ↦ Eventually.of_forall fun b ↦
      (log_longProbe_idealMassivePartition_eq b (T u) (hρ u) (k + 1)).le)

/-- Specialization to a convergent scaled width. -/
theorem eventually_canonicalTerminalShortDensityError_thermal
    {ι σ : Type*} {dilute : Filter ι} {large : Filter σ}
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ u, 0 < ρ u) (hρ₀ : Tendsto ρ dilute (𝓝 0))
    (T : ι → Temperature) (μ : ι → ℝ)
    (m n : σ → ι → Box → ℕ) (hm : ∀ s u b, 0 < m s u b) (hn : ∀ s u b, 0 < n s u b)
    (site : ∀ s u b, Fin 3 → Fin (m s u b)) (cell : ∀ s u b, Fin 3 → Fin (n s u b))
    (w : σ → ι → Box → ℝ) (hw : ∀ s u b, 0 ≤ w s u b) (hw₁ : ∀ s u b, w s u b < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hThermal : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hCube : ∀ s, Tendsto (fun p : ι × Box ↦ torusTerminalCubeWidth p.2.side (m s p.1 p.2)
      (n s p.1 p.2) (w s p.1 p.2) / densityLength (ρ p.1)) (volumeThenDilute dilute ρ) (𝓝 (width s)))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun u ↦ scaledInverseTemperature (ρ u) (T u)) dilute (𝓝 β))
    (hRate : Tendsto (fun u ↦ (T u).val⁻¹ * μ u) dilute (𝓝 0))
    (hSupport : ∀ M : ℕ, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u), ∀ k ≤ min b.particles (2 * M),
      canonicalFreeEnergy b v (T u) - μ u * k ≤ canonicalFreeEnergy (b.withParticles (b.particles - k)) v (T u)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ u in dilute, ∀ᶠ b in thermodynamic (ρ u),
      canonicalTerminalShortDensityError b v (T u)
        (torusTerminalCube b.side (site s u b) (w s u b) (cell s u b)) (P s) (ρ u) thermal < ε := by
  obtain ⟨hHalf, hLower, hSmall⟩ := terminalShortCycle_halfWidth P width hWidth _ hCube hSame
  exact eventually_canonicalTerminalShortDensityError_thermal_of_width_lower
    v ρ hρ hρ₀ T μ m n hm hn site cell w hw hw₁ P (fun s ↦ width s / 2) hHalf hβ hThermal hLower hCutoff hSmall
    hTemp hRate hSupport


end
end BoseEinstein
