import BoseEinstein.AdjacentFreeEnergyThermodynamic
import BoseEinstein.CanonicalExchangeOccupancyBootstrap
import BoseEinstein.LocalEquilibriumEntropyDefect
import BoseEinstein.LocalNumberTailFreeEnergy
import BoseEinstein.LocalStateTranslation
import Mathlib.Data.EReal.Basic

/-!
# Global canonical supporting lines

Adjacent free energies control a neighborhood of the reference density.
On compact densities the bulk supporting line absorbs the finite-volume error.
An affine high-density bound with a larger slope handles all remaining sectors.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

open MeasureTheory

private theorem eventually_thermodynamic_rectangle {d : ℝ} {P : Box → Prop}
    (h : ∀ᶠ b in thermodynamic d, P b) :
    ∃ L : ℝ, ∃ U ∈ 𝓝 d, ∀ b : Box, L ≤ b.side.val → b.density ∈ U → P b := by
  change {b | P b} ∈ comap (fun b : Box ↦ b.side.val) atTop ⊓ comap Box.density (𝓝 d) at h
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff_superset.mp h
  obtain ⟨S, hS, hSA⟩ := mem_comap.mp hA
  obtain ⟨U, hU, hUB⟩ := mem_comap.mp hB
  obtain ⟨L, hL⟩ := eventually_atTop.mp hS
  exact ⟨L, U, hU, fun b hb hd ↦ hAB ⟨hSA (hL _ hb), hUB hd⟩⟩

/-- A property holding in the thermodynamic filter at each compact density
holds for all sectors in that density range above one side threshold. -/
theorem exists_sideThreshold_of_thermodynamic_on_compact {K : Set ℝ} (hK : IsCompact K)
    {P : Box → Prop} (h : ∀ d ∈ K, ∀ᶠ b in thermodynamic d, P b) :
    ∃ L : ℝ, ∀ b : Box, L ≤ b.side.val → b.density ∈ K → P b := by
  classical
  choose L U hU hR using fun d : K ↦ eventually_thermodynamic_rectangle (h d d.property)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun d hd ↦ U ⟨d, hd⟩) (fun d hd ↦ hU ⟨d, hd⟩)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((eventually_all_finset t).mpr
    (fun d _ ↦ eventually_ge_atTop (L d)))
  refine ⟨L₀, fun b hb hd ↦ ?_⟩
  have hs := ht hd
  simp only [mem_iUnion] at hs
  obtain ⟨d, hdt, hdu⟩ := hs
  exact hR d b (hL₀ _ hb d hdt) hdu

/-- Summing adjacent sector estimates on the interval between the two
indices gives an affine bound with an error proportional to their distance. -/
theorem supportingLine_of_adjacentFreeEnergy {F : ℕ → ℝ} {j N : ℕ} {s ε : ℝ}
    (h : ∀ k : ℕ, min j N < k → k ≤ max j N → |F k - F (k - 1) - s| ≤ ε) :
    F N + s * ((j : ℝ) - N) - ε * |(j : ℝ) - N| ≤ F j := by
  have hSum (m n : ℕ) (hmn : m ≤ n)
      (hInterval : ∀ k : ℕ, m < k → k ≤ n → |F k - F (k - 1) - s| ≤ ε) :
      |F n - F m - s * ((n : ℝ) - m)| ≤ ε * ((n : ℝ) - m) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hLast := hInterval (n + 1) (by omega) le_rfl
      have hPrev := ih (fun k hk hkn ↦ hInterval k hk (by omega))
      rw [Nat.add_sub_cancel] at hLast
      rw [Nat.cast_succ]
      calc
        _ = |(F n - F m - s * ((n : ℝ) - m)) + (F (n + 1) - F n - s)| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hPrev, hLast])
  rcases le_total N j with hj | hj
  · have hs := hSum N j hj (by simpa only [min_eq_right hj, max_eq_left hj] using h)
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj))]
    linarith only [(abs_le.mp hs).1]
  · have hs := hSum j N hj (by simpa only [min_eq_left hj, max_eq_right hj] using h)
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hj))]
    linarith only [(abs_le.mp hs).2]

private theorem bulk_supportingLine {D : ℝ} {f : ℝ → ℝ} (hD : 1 ∈ Icc (0 : ℝ) D)
    (hf : ConvexOn ℝ (Icc 0 D) f) {s : ℝ} (hd : HasDerivAt f s 1) {d : ℝ}
    (h : d ∈ Icc (0 : ℝ) D) : f 1 + s * (d - 1) ≤ f d := by
  rcases lt_trichotomy d 1 with hlt | rfl | hgt
  · have hSl := hf.slope_le_deriv h hD hlt hd.differentiableAt
    rw [hd.deriv, slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hSl
    linarith only [hSl]
  · simp
  · have hSl := hf.deriv_le_slope hD h hgt hd.differentiableAt
    rw [hd.deriv, slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hSl
    linarith only [hSl]

private theorem Box.withParticles_density_monotone (b : Box) :
    Monotone (fun j ↦ (b.withParticles j).density) := by
  intro j k hjk
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) b.volume_pos.le

/-- At fixed interaction and temperature, the bulk and adjacent limits
give a single sector bound for every sufficiently large reference box.
The compact limit includes the vacuum. The high-density estimate is only
needed on admissible sectors and must have a strict margin at the ceiling. -/
theorem eventually_globalSupportingLine_of_thermodynamic {F : Box → ℝ}
    {allowed : Box → Prop} {f : ℝ → ℝ} {D s ε a c : ℝ}
    (hD : 1 ≤ D) (hε : 0 < ε) (hf : ConvexOn ℝ (Icc 0 D) f)
    (hd : HasDerivAt f s 1)
    (hLim : ∀ d ∈ Icc (0 : ℝ) D,
      Tendsto (fun b : Box ↦ F b / b.volume) (thermodynamic d) (𝓝 (f d)))
    (hAdj : Tendsto (fun b : Box ↦ F b - F (b.withParticles (b.particles - 1)))
      (thermodynamic 1) (𝓝 s))
    (ha : s ≤ a) (hCeiling : f 1 < (a - s) * D + s - c)
    (hLarge : ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, D < (b.withParticles j).density →
      allowed (b.withParticles j) →
      a * (b.withParticles j).density - c ≤ F (b.withParticles j) / b.volume) :
    ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, allowed (b.withParticles j) →
      F b + s * ((j : ℝ) - b.particles) - ε * |(j : ℝ) - b.particles| ≤ F (b.withParticles j) := by
  have hOne : (1 : ℝ) ∈ Icc 0 D := ⟨zero_le_one, hD⟩
  have hNear : ∀ᶠ b in thermodynamic 1, |F b - F (b.withParticles (b.particles - 1)) - s| ≤ ε :=
    ((Metric.tendsto_nhds.mp hAdj) ε hε).mono fun b hb ↦ (by simpa only [Real.dist_eq] using hb.le)
  obtain ⟨L, U, hU, hNear⟩ := eventually_thermodynamic_rectangle hNear
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp hU
  let A (b : Box) := F b / b.volume - s * (b.density - 1)
  have hA (d : ℝ) (hd : d ∈ Icc (0 : ℝ) D) :
      Tendsto A (thermodynamic d) (𝓝 (f d - s * (d - 1))) :=
    (hLim d hd).sub (((tendsto_density_thermodynamic d).sub_const 1).const_mul s)
  have hAOne : Tendsto A (thermodynamic 1) (𝓝 (f 1)) := by
    simpa only [sub_self, mul_zero, sub_zero] using hA 1 hOne
  have hTol : 0 < ε * η / 4 := div_pos (mul_pos hε hη) (by norm_num)
  obtain ⟨L', hCompact⟩ := exists_sideThreshold_of_thermodynamic_on_compact
    (K := Icc (0 : ℝ) D) isCompact_Icc (P := fun b ↦ f 1 - ε * η / 4 ≤ A b) (fun d hD' ↦
      ((tendsto_order.1 (hA d hD')).1 _ (by linarith only [hTol, bulk_supportingLine hOne hf hd hD'])).mono
        fun _ hb ↦ hb.le)
  have hRefClose := (Metric.tendsto_nhds.mp (tendsto_density_thermodynamic 1)) (η / 2) (by positivity)
  filter_upwards [(tendsto_atTop.mp (tendsto_side_thermodynamic 1)) L,
    (tendsto_atTop.mp (tendsto_side_thermodynamic 1)) L', hRefClose,
    (tendsto_order.mp hAOne).2 (f 1 + ε * η / 4) (by linarith only [hTol]),
    (tendsto_order.mp hAOne).2 _ hCeiling, hLarge] with b hb hb' hRef hBase hCeil hHigh
  intro j hj
  rw [Real.dist_eq] at hRef
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  by_cases hClose : |(b.withParticles j).density - 1| < η
  · rw [← hSelf] at hRef
    refine (supportingLine_of_adjacentFreeEnergy (F := fun k ↦ F (b.withParticles k)) ?_).trans_eq rfl
    · simpa only [hSelf] using (show ∀ k : ℕ, min j b.particles < k → k ≤ max j b.particles →
          |F (b.withParticles k) - F (b.withParticles (k - 1)) - s| ≤ ε from by
        intro k hk hkn
        apply hNear (b.withParticles k) hb
        apply hηU
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hBetween₁ := b.withParticles_density_monotone hk.le
        have hBetween₂ := b.withParticles_density_monotone hkn
        rcases le_total j b.particles with hjn | hnj
        · rw [min_eq_left hjn] at hBetween₁
          rw [max_eq_right hjn] at hBetween₂
          exact ⟨by linarith only [hBetween₁, (abs_lt.mp hClose).1],
            by linarith only [hBetween₂, (abs_lt.mp hRef).2, hη]⟩
        · rw [min_eq_right hnj] at hBetween₁
          rw [max_eq_left hnj] at hBetween₂
          exact ⟨by linarith only [hBetween₁, (abs_lt.mp hRef).1, hη],
            by linarith only [hBetween₂, (abs_lt.mp hClose).2]⟩)
  suffices hNorm : A b - A (b.withParticles j) ≤ ε * |(b.withParticles j).density - b.density| by
    have hMul := mul_le_mul_of_nonneg_right hNorm b.volume_pos.le
    have hLeft : (A b - A (b.withParticles j)) * b.volume = F b - F (b.withParticles j) +
        s * ((j : ℝ) - b.particles) := by
      change (F b / b.volume - s * ((b.particles : ℝ) / b.volume - 1) -
        (F (b.withParticles j) / b.volume - s * ((j : ℝ) / b.volume - 1))) * b.volume = _
      field_simp [b.volume_pos.ne']
      ring
    have hRight : (ε * |(b.withParticles j).density - b.density|) * b.volume =
        ε * |(j : ℝ) - b.particles| := by
      change (ε * |(j : ℝ) / b.volume - (b.particles : ℝ) / b.volume|) * b.volume = _
      rw [← sub_div, abs_div, abs_of_pos b.volume_pos, mul_assoc, div_mul_cancel₀ _ b.volume_pos.ne']
    rw [hLeft, hRight] at hMul
    linarith only [hMul]
  by_cases hjD : (b.withParticles j).density ≤ D
  · have hj₀ : 0 ≤ (b.withParticles j).density := div_nonneg (Nat.cast_nonneg j) b.volume_pos.le
    have hLow := hCompact (b.withParticles j) hb' ⟨hj₀, hjD⟩
    have hSep : η / 2 ≤ |(b.withParticles j).density - b.density| := by
      linarith only [le_of_not_gt hClose, hRef, abs_sub_le (b.withParticles j).density b.density 1]
    linarith only [hLow, hBase, mul_le_mul_of_nonneg_left hSep hε.le]
  · have hAffine := hHigh j (lt_of_not_ge hjD) hj
    have hGain := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hjD)) (sub_nonneg.mpr ha)
    have hDiff : A b ≤ A (b.withParticles j) := by
      change a * (b.withParticles j).density - c ≤ F (b.withParticles j) / (b.withParticles j).volume at hAffine
      dsimp only [A] at ⊢
      linarith only [hAffine, hGain, hCeil]
    exact (sub_nonpos.mpr hDiff).trans (mul_nonneg hε.le (abs_nonneg _))

/-- Extended canonical free energy assigns infinity to sectors without a
positive partition function, including forbidden hard-sphere sectors. -/
def canonicalFreeEnergyEReal (b : Box) (v : Interaction) (T : Temperature) : EReal :=
  if 0 < interactionPartitionFunction b v T then (canonicalFreeEnergy b v T : EReal) else ⊤

/-- The finite supporting-line estimate extends to every particle number
when free energy in a forbidden sector is taken to be infinite. -/
theorem canonicalFreeEnergyEReal_ge_of_pos_partition (v : Interaction) (T : Temperature)
    {b : Box} {a : ℝ}
    (h : 0 < interactionPartitionFunction b v T → a ≤ canonicalFreeEnergy b v T) :
    (a : EReal) ≤ canonicalFreeEnergyEReal b v T := by
  unfold canonicalFreeEnergyEReal
  split
  · exact EReal.coe_le_coe (h ‹_›)
  · exact le_top

/-- The canonical supporting line holds simultaneously in all sectors at
fixed interaction and temperature in the thermodynamic limit at density one. -/
theorem eventually_canonicalSupportingLine_of_thermodynamic
    (v : Interaction) (T : Temperature) {f : ℝ → ℝ} {D s u a c : ℝ}
    (hD : 1 ≤ D) (hu : 0 < u) (hf : ConvexOn ℝ (Icc 0 D) f) (hd : HasDerivAt f s 1)
    (hLim : ∀ d ∈ Icc (0 : ℝ) D, Tendsto (fun b : Box ↦ canonicalFreeEnergy b v T / b.volume)
      (thermodynamic d) (𝓝 (f d)))
    (hAdj : Tendsto (fun b : Box ↦ canonicalFreeEnergy b v T -
      canonicalFreeEnergy (b.withParticles (b.particles - 1)) v T) (thermodynamic 1) (𝓝 s))
    (ha : s ≤ a) (hCeiling : f 1 < (a - s) * D + s - c)
    (hLarge : ∀ᶠ b in thermodynamic 1, ∀ j : ℕ, D < (b.withParticles j).density →
      0 < interactionPartitionFunction (b.withParticles j) v T →
      a * (b.withParticles j).density - c ≤ canonicalFreeEnergy (b.withParticles j) v T / b.volume) :
    ∀ᶠ b in thermodynamic 1, ∀ j : ℕ,
      ((canonicalFreeEnergy b v T + s * ((j : ℝ) - b.particles) -
        u ^ 2 * |(j : ℝ) - b.particles| : ℝ) : EReal) ≤ canonicalFreeEnergyEReal (b.withParticles j) v T := by
  refine (eventually_globalSupportingLine_of_thermodynamic
    (allowed := fun b ↦ 0 < interactionPartitionFunction b v T)
    hD (sq_pos_of_pos hu) hf hd hLim hAdj ha hCeiling hLarge).mono fun b hb j ↦ ?_
  exact canonicalFreeEnergyEReal_ge_of_pos_partition v T (hb j)

/-- A multiple-occupancy estimate with bounded defect coefficients gives
an affine lower bound on free energy. The mesh loss in the count becomes
an intercept of order `u / l^6`. -/
theorem highDensity_freeEnergy_bound_of_multipleOccupancy
    {u l c K C J V W R U F P m : ℝ} (hu : 0 < u) (hl : 0 < l) (hK : 0 < K)
    (hCount : c * J - V / l ^ 3 ≤ W)
    (hMultiple : (u / l ^ 3) * W ≤ K * (R + U) + C * (u / l ^ 6) * V)
    (hF : F + P = R + U - m * J) :
    (c / K * (u / l ^ 3) - m) * J - ((1 + C) / K) * (u / l ^ 6) * V ≤ F + P := by
  have h := (mul_le_mul_of_nonneg_left hCount (div_pos hu (pow_pos hl 3)).le).trans hMultiple
  have hN : (u / l ^ 3) * (V / l ^ 3) = (u / l ^ 6) * V := by
    field_simp [hl.ne']
  have hM : K * ((c / K * (u / l ^ 3) - m) * J - ((1 + C) / K) * (u / l ^ 6) * V) =
      (u / l ^ 3) * (c * J) - (1 + C) * (u / l ^ 6) * V - K * m * J := by
    field_simp [hK.ne', hl.ne']
    ring
  apply (mul_le_mul_iff_right₀ hK).mp
  rw [hM, hF, mul_sub]
  rw [mul_sub, hN] at h
  linarith only [h]

/-- A uniform excess-slope bound allows one density ceiling to be chosen
before taking the dilute limit. Here `p` is the pressure added to the
reference specific free energy. -/
theorem exists_densityCeiling_of_scaledSupportingGap {K γ : ℝ} (hγ : 0 < γ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {u a s p f₁ c : ℝ}, 0 < u → γ * u ≤ a - s →
      f₁ + p - s + c ≤ K * u → f₁ < (a - s) * D + s - (c + p) := by
  let D := max 1 ((K + 1) / γ)
  have hD₁ : 1 ≤ D := le_max_left _ _
  refine ⟨D, hD₁, ?_⟩
  intro u a s p f₁ c hu hSlope hBase
  have hD : (K + 1) / γ ≤ D := le_max_right _ _
  have hMargin := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hD) hu.le
  have hGain := mul_le_mul_of_nonneg_right hSlope (zero_le_one.trans hD₁)
  linarith only [hBase, hMargin, hGain, hu]

private theorem SectorSpectralTrial.localParticleMean_eq_localNumberTailMean_zero
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) {Q : Set (Torus b.side)}
    (hQ : MeasurableSet Q) : s.localParticleMean Q = s.localNumberTailMean Q 0 := by
  classical
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  let A (j : Fin b.particles) : Set (Configuration b) := {X | X j ∈ Q}
  have hA (j : Fin b.particles) : MeasurableSet (A j) := (measurable_pi_apply j) hQ
  have hψ (i : s.Index) : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
  have hNorm : Summable (fun i ↦ s.weight i * ‖ψ i‖ ^ 2) := by
    simpa only [hψ, one_pow, mul_one] using s.weight_sum.summable
  have hSummable (j : Fin b.particles) :=
    summable_weighted_setIntegral_lp_norm_sq s.weight ψ s.weight_nonneg hNorm (A j)
  have hCount (X : Configuration b) : numberTail 0 (localNumber Q X) =
      ∑ j : Fin b.particles, (if X j ∈ Q then 1 else 0 : ℝ) := by
    have hZero (n : ℕ) : numberTail 0 n = (n : ℝ) := by cases n <;> simp [numberTail]
    simp only [hZero, localNumber, localCellLabels, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hInt (i : s.Index) : (∫ X, numberTail 0 (localNumber Q X) * ‖ψ i X‖ ^ 2) =
      ∑ j : Fin b.particles, ∫ X in A j, ‖ψ i X‖ ^ 2 := by
    have hw : Integrable (fun X ↦ ‖ψ i X‖ ^ 2) := (Lp.memLp (ψ i)).integrable_norm_pow (by norm_num)
    simp_rw [hCount, Finset.sum_mul]
    have hIndicator (j : Fin b.particles) (X : Configuration b) :
        (if X j ∈ Q then 1 else 0 : ℝ) * ‖ψ i X‖ ^ 2 = (A j).indicator (fun X ↦ ‖ψ i X‖ ^ 2) X := by
      by_cases h : X j ∈ Q <;> simp [A, h]
    simp_rw [hIndicator]
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hw.indicator (hA j))]
    simp_rw [integral_indicator (hA _)]
  calc
    _ = ∑' i, ∑ j, s.weight i * ∫ X in A j, ‖ψ i X‖ ^ 2 :=
      (Summable.tsum_finsetSum fun j _ ↦ hSummable j).symm
    _ = _ := tsum_congr fun i ↦ by rw [← Finset.mul_sum, ← hInt i]

private theorem localSupportingGrid_volume (L : SideLength) (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 L.val) :
    (volume : Measure (Torus L)).real (localTorusPositionLift L ⁻¹' localHalfOpenCube o l) = l ^ 3 := by
  have h := (measurePreserving_localTorusPositionLift L).restrict_preimage (measurableSet_localHalfOpenCube o l)
  rw [Measure.restrict_restrict_of_subset hSub] at h
  have he := congrArg (fun μ : Measure (Fin 3 → ℝ) ↦ μ univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    restrict_localHalfOpenCube_eq, Measure.restrict_apply_univ, volume_localClosedCube o hl] at he
  rw [measureReal_def, he, ENNReal.toReal_ofReal (pow_nonneg hl _)]

/-- A cubical grid captures its volume fraction of the total mean number
in a stationary sector. At most one particle per cell is omitted by the
multiple count. -/
theorem SectorSpectralTrial.meanParticles_le_gridMultipleCount
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (hInv : s.translationInvariantSpatialMeans)
    (a : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p : ℕ)
    (hSub : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 b.side.val) :
    (l * (p : ℝ)) ^ 3 / b.volume * (b.particles : ℝ) ≤
      (p : ℝ) ^ 3 + s.localGridMultipleCountMean a l (localSubdivisionFinset p) := by
  classical
  let Q (k : Fin 3 → Fin p) := localTorusPositionLift b.side ⁻¹'
    localHalfOpenCube (localGridOrigin a l (localSubdivisionIndex p k)) l
  have hQ (k : Fin 3 → Fin p) : MeasurableSet (Q k) :=
    (measurePreserving_localTorusPositionLift b.side).measurable (measurableSet_localHalfOpenCube _ _)
  have hUnion : (⋃ k, Q k) = localTorusPositionLift b.side ⁻¹' localHalfOpenCube a (l * p) := by
    dsimp only [Q]
    rw [← preimage_iUnion, iUnion_localHalfOpenCube_subdivision a hl p]
  have hDisj : Pairwise (fun c d ↦ Disjoint (Q c) (Q d)) := by
    intro c d hcd
    exact Set.disjoint_left.2 (fun _ hx hy ↦
      Set.disjoint_left.1 (pairwise_disjoint_localHalfOpenCube_subdivision a hl p hcd) hx hy)
  have hVol := localSupportingGrid_volume b.side a (mul_nonneg hl.le (Nat.cast_nonneg p)) hSub
  have hMean := s.localParticleMean_eq hInv (MeasurableSet.iUnion hQ)
  rw [s.localParticleMean_eq_localNumberTailMean_zero (MeasurableSet.iUnion hQ), hUnion, hVol] at hMean
  rw [Box.volume, ← hMean, ← hUnion]
  let N (i : s.Index) := localTorusGridMultipleCountMean b a l (localSubdivisionFinset p) (formEmbedding b v (s.state i)).val
  have hConst := s.weight_sum.mul_right ((p : ℝ) ^ 3)
  have hTotal := hConst.add (s.localGridMultipleCountMean_hasSum a l (localSubdivisionFinset p)).1
  rw [one_mul] at hTotal
  refine hasSum_le (fun i ↦ ?_) (s.localNumberTailMean_hasSum (MeasurableSet.iUnion hQ) 0).1 hTotal
  let ψ := (formEmbedding b v (s.state i)).val
  let w (X : Configuration b) := ‖ψ X‖ ^ 2
  have hw : Integrable w := (Lp.memLp ψ).integrable_norm_pow (by norm_num)
  have hw₁ : ∫ X, w X = 1 := by
    dsimp only [w]
    rw [integral_lp_norm_sq, show ‖ψ‖ = 1 from s.orthonormal_state.norm_eq_one i, one_pow]
  have hCount := exchange_integral_localNumber_le_card_add_sum_multiple Q hQ hDisj hw
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hw₁
  have hCast (n : ℕ) : numberTail 0 n = (n : ℝ) := by cases n <;> simp [numberTail]
  have hCard : Fintype.card (Fin 3 → Fin p) = p ^ 3 := by simp
  have hPoint : (∫ X, numberTail 0 (localNumber (⋃ k, Q k) X) * w X) ≤ (p : ℝ) ^ 3 + N i := by
    simpa only [hCast, hCard, Nat.cast_pow, N, localTorusGridMultipleCountMean, localSubdivisionFinset,
      Finset.sum_map, Q, w] using hCount
  exact (mul_le_mul_of_nonneg_left hPoint (s.weight_nonneg i)).trans_eq (mul_add _ _ _)

/-- For a mesh that covers at least an eighth of the torus, the physical
multiple count bounds the Fock mean number up to the singleton losses. -/
theorem FockSpectralTrial.meanParticles_div_eight_sub_le_gridMultipleCount
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) (hInv : s.translationInvariantSpatialMeans)
    (a : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p : ℕ)
    (hSub : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 L.val)
    (hSize : L.val ≤ 2 * l * (p : ℝ)) :
    s.meanParticles / 8 - L.val ^ 3 / l ^ 3 ≤ s.localGridMultipleCountMean a l (localSubdivisionFinset p) := by
  have hV : 0 < L.val ^ 3 := pow_pos L.property 3
  have hVol : L.val ^ 3 ≤ 8 * (l * (p : ℝ)) ^ 3 := by
    have hCube := pow_le_pow_left₀ L.property.le hSize 3
    calc
      _ ≤ _ := hCube
      _ = _ := by ring
  have hFraction : (1 / 8 : ℝ) ≤ (l * (p : ℝ)) ^ 3 / L.val ^ 3 := (le_div_iff₀ hV).mpr (by linarith only [hVol])
  have hCard : (p : ℝ) ^ 3 ≤ L.val ^ 3 / l ^ 3 := by
    have hCap := measureReal_mono (μ := (volume : Measure (Torus L)))
      (subset_univ (localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)))
    rw [localSupportingGrid_volume L a (mul_nonneg hl.le (Nat.cast_nonneg p)) hSub,
      localState_torusVolumeReal] at hCap
    apply (le_div_iff₀ (pow_pos hl 3)).mpr
    simpa only [mul_pow, mul_comm ((p : ℝ) ^ 3)] using hCap
  have hHas : HasSum (fun n : ℕ ↦ s.numberWeight n * ((1 / 8 : ℝ) * (n : ℝ) - L.val ^ 3 / l ^ 3))
      (s.meanParticles / 8 - L.val ^ 3 / l ^ 3) := by
    convert (s.number_summable.hasSum.mul_left (1 / 8 : ℝ)).sub
      (s.numberWeight_sum.mul_left (L.val ^ 3 / l ^ 3)) using 1
    · funext n
      ring
    · unfold FockSpectralTrial.meanParticles
      ring
  refine hasSum_le (fun n ↦ ?_) hHas (s.localGridMultipleCountMean_hasSum a l (localSubdivisionFinset p))
  by_cases hn : 0 < s.numberWeight n
  · rw [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn]
    have h := (s.sector n hn).meanParticles_le_gridMultipleCount (hInv n hn) a hl p hSub
    have hlower := mul_le_mul_of_nonneg_right hFraction (Nat.cast_nonneg n)
    apply mul_le_mul_of_nonneg_left _ hn.le
    change (l * (p : ℝ)) ^ 3 / L.val ^ 3 * (n : ℝ) ≤ _ at h
    linarith only [h, hlower, hCard]
  · have hZero := le_antisymm (not_lt.mp hn) (s.numberWeight_nonneg n)
    simp [FockSpectralTrial.weightedSectorObservable, hZero]

/-- The interior grid used in the kinetic estimate can be chosen to
certify the physical count input to the high-density bound. -/
theorem FockSpectralTrial.exists_gridMultipleCount_lower_bound
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) (hInv : s.translationInvariantSpatialMeans)
    {l : ℝ} (hl : 0 < l) (hL : 14 * l ≤ L.val) :
    ∃ (a : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)),
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin a l k) l ⊆ localHalfOpenCube 0 L.val) ∧
      s.meanParticles / 8 - L.val ^ 3 / l ^ 3 ≤ s.localGridMultipleCountMean a l I := by
  obtain ⟨p, _, hSize, hFit⟩ := exists_localTorusGrid_packing L hl hL
  let a : Fin 3 → ℝ := fun _ ↦ 3 * l
  have hSub : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 L.val := by
    rw [← iUnion_localHalfOpenCube_subdivision a hl p]
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    apply hFit k
    let o := localGridOrigin a l (localSubdivisionIndex p k)
    change x ∈ localGridEnlargedCube o l
    intro j hj
    have h : o j ≤ x j ∧ x j < o j + l := hk j hj
    exact ⟨by linarith only [hl, h.1], by linarith only [hl, h.2]⟩
  refine ⟨a, localSubdivisionFinset p, ?_, s.meanParticles_div_eight_sub_le_gridMultipleCount hInv a hl p hSub hSize⟩
  intro k hk
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hk
  exact hFit r

private def cutoffTiltBound (j : ℕ) : ℝ :=
  (2 / rescaledKineticCoefficient) * (1 + 2 ^ (2 * j) * ((2 * j).factorial : ℝ))

private theorem cutoffTiltBound_nonneg (j : ℕ) : 0 ≤ cutoffTiltBound j := by
  unfold cutoffTiltBound
  have := rescaledKineticCoefficient_pos
  positivity

/-- At a fixed mesh scale, choosing the dilute parameter at most the
square of the scale absorbs the inverse logarithmic momentum tilt into
a constant independent of the mesh scale. -/
private theorem cutoffTilt_inv_mul_div_le {u l : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hl : 0 < l) (hul : u ≤ l ^ 2) (j : ℕ) :
    (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹ * (u / l) ≤ cutoffTiltBound j := by
  let P := -Real.log u
  have hP : 0 ≤ P := neg_nonneg.mpr (Real.log_nonpos hu.le hu₁)
  have hSqrt : 0 < √u := Real.sqrt_pos.mpr hu
  have hSqrtL : √u ≤ l := (Real.sqrt_le_left hl.le).mpr hul
  have hU : u ≤ l := by
    have hSqrtOne : √u ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa using hu₁)
    calc
      u = √u * √u := (Real.mul_self_sqrt hu.le).symm
      _ ≤ √u * 1 := mul_le_mul_of_nonneg_left hSqrtOne hSqrt.le
      _ ≤ l := by simpa only [mul_one] using hSqrtL
  have hExp : u * Real.exp (P / 2) = √u := by
    rw [show P / 2 = -(Real.log u / 2) by unfold P; ring,
      Real.exp_neg, Real.exp_half, Real.exp_log hu]
    change u / √u = √u
    exact (div_eq_iff hSqrt.ne').2 (Real.mul_self_sqrt hu.le).symm
  have hFact : 0 < ((2 * j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hPow : u * P ^ (2 * j) ≤ l * (2 ^ (2 * j) * ((2 * j).factorial : ℝ)) := calc
    _ = u * (2 ^ (2 * j) * (P / 2) ^ (2 * j)) := by
      rw [← mul_pow, show 2 * (P / 2) = P by ring]
    _ ≤ u * (2 ^ (2 * j) * (Real.exp (P / 2) * ((2 * j).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hFact).1 (Real.pow_div_factorial_le_exp (P / 2) (by positivity) _))
        (by positivity)) hu.le
    _ = √u * (2 ^ (2 * j) * ((2 * j).factorial : ℝ)) := by rw [← hExp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSqrtL (by positivity)
  change (lowMomentumTiltCoefficient P j)⁻¹ * (u / l) ≤ cutoffTiltBound j
  have hNum : u + u * P ^ (2 * j) ≤ l * (1 + 2 ^ (2 * j) * ((2 * j).factorial : ℝ)) := by
    linarith only [hU, hPow]
  unfold lowMomentumTiltCoefficient cutoffTiltBound
  rw [inv_div]
  have h := rescaledKineticCoefficient_pos
  exact (show _ = (2 / rescaledKineticCoefficient) * ((u + u * P ^ (2 * j)) / l) by ring).le.trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mpr (by simpa only [mul_comm l] using hNum)) (by positivity))

/-- The physical grid and momentum estimates yield the affine high-density
bound for spectral Fock trials. The mesh must capture at least an eighth
of the mean number, up to one particle per cell. -/
theorem exists_highDensity_fockSpectralFreeEnergy_bound
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ a C u₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ (L : SideLength) (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u β m : ℝ} (hβ : β₀ ≤ β),
      1 ≤ L.val → 0 < l → l ≤ 1 → 0 < u → u ≤ u₀ → u ≤ l ^ 2 → u * R₀ ≤ l / 2 → 0 < m →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ (v : Interaction), LocalTorusComparisonProfile v f u R₀ →
      ∀ s : FockSpectralTrial L v, Summable s.weightedSectorEnergy → 0 ≤ s.massiveReferenceDefect β m →
      s.meanParticles / 8 - L.val ^ 3 / l ^ 3 ≤ s.localGridMultipleCountMean base l I →
      (a * (u / l ^ 3) - m) * s.meanParticles - C * (u / l ^ 6) * L.val ^ 3 ≤
        s.rescaledFreeEnergy (hβ₀.trans_le hβ) + massiveIdealLogPartition L β m / β := by
  obtain ⟨A, B, C, D, D₀, D₁, D₂, u₀, hA, hB, hC, hD, hD₀, hD₁, hD₂, hu₀, hGrid⟩ :=
    exists_localTorusMultipleGrid_fockSpectral_defect_bound f hf hf₀ hM hSupp hPos hβ₀
  let κ := rescaledKineticCoefficient
  have hκ : 0 < κ := rescaledKineticCoefficient_pos
  let G := cutoffTiltBound 0 + cutoffTiltBound 1 + cutoffTiltBound 2
  have hG : 0 ≤ G := add_nonneg (add_nonneg (cutoffTiltBound_nonneg 0) (cutoffTiltBound_nonneg 1))
    (cutoffTiltBound_nonneg 2)
  let K := 1 + A / κ + B + C * G
  let W := B * D + C * (D₀ + D₁ + D₂)
  have hK : 0 < K := by positivity
  have hW : 0 ≤ W := by positivity
  refine ⟨(1 / 8) / K, (1 + W) / K, min u₀ 1, by positivity, by positivity,
    lt_min hu₀ zero_lt_one, ?_⟩
  intro L base I l u β m hβ hL hl hl₁ hu hu' hul₂ hRad hm hFit v hProfile s hEnergy hR hCount
  let V := L.val ^ 3
  let R := s.massiveReferenceDefect β m
  let U := s.rescaledEnergyAboveKinetic
  let q (j : ℕ) := (lowMomentumTiltCoefficient (-Real.log u) j)⁻¹
  have hV : 0 ≤ V := pow_nonneg L.property.le _
  have hU : 0 ≤ U := s.rescaledEnergyAboveKinetic_nonneg hEnergy
  have hu₁ := hu'.trans (min_le_right _ _)
  have hPow (n : ℕ) : l ^ n ≤ 1 := (pow_le_pow_left₀ hl.le hl₁ n).trans_eq (one_pow n)
  have hul : u ≤ l := hul₂.trans (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hl₁ hl.le)
  have hq (j : ℕ) : 0 ≤ q j := inv_nonneg.mpr
    (lowMomentumTiltCoefficient_pos (neg_nonneg.mpr (Real.log_nonpos hu.le hu₁)) j).le
  have hqBound : q 0 + l ^ 2 * q 1 + l ^ 4 * q 2 ≤ q 0 + q 1 + q 2 := by
    linarith only [mul_le_mul_of_nonneg_right (hPow 2) (hq 1), mul_le_mul_of_nonneg_right (hPow 4) (hq 2)]
  have hTilt : (u / l) * (q 0 + l ^ 2 * q 1 + l ^ 4 * q 2) ≤ G := calc
    _ ≤ (u / l) * (q 0 + q 1 + q 2) := mul_le_mul_of_nonneg_left hqBound (div_pos hu hl).le
    _ = q 0 * (u / l) + q 1 * (u / l) + q 2 * (u / l) := by ring
    _ ≤ G := add_le_add (add_le_add (cutoffTilt_inv_mul_div_le hu hu₁ hl hul₂ 0)
      (cutoffTilt_inv_mul_div_le hu hu₁ hl hul₂ 1)) (cutoffTilt_inv_mul_div_le hu hu₁ hl hul₂ 2)
  have hMom : D₀ + l ^ 2 * D₁ + l ^ 4 * D₂ ≤ D₀ + D₁ + D₂ := by
    linarith only [mul_le_mul_of_nonneg_right (hPow 2) hD₁.le, mul_le_mul_of_nonneg_right (hPow 4) hD₂.le]
  have hl₆ : l ^ 6 ≤ l := by
    simpa only [show (6 : ℕ) = 5 + 1 by decide, pow_succ, one_mul] using
      mul_le_mul_of_nonneg_right (hPow 5) hl.le
  have hu₆ : u ≤ u / l ^ 6 := (le_div_iff₀ (pow_pos hl 6)).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hPow 6) hu.le)
  have hConst : (C * u / l) * ((D₀ + l ^ 2 * D₁ + l ^ 4 * D₂) * V) ≤
      C * (D₀ + D₁ + D₂) * (u / l ^ 6) * V := calc
    _ ≤ (C * u / l) * ((D₀ + D₁ + D₂) * V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMom hV) (by positivity)
    _ = C * (D₀ + D₁ + D₂) * (u / l) * V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hu.le (pow_pos hl 6) hl₆) (by positivity)) hV
  have hQuadratic : B * (D * u ^ 2 * V) ≤ B * D * (u / l ^ 6) * V := by
    have hSq : u ^ 2 ≤ u := by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hu₁ hu.le
    calc
      _ = B * D * u ^ 2 * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSq.trans hu₆) (by positivity)) hV
  have hDefect : (C * u / l) * ((q 0 + l ^ 2 * q 1 + l ^ 4 * q 2) * R) ≤ C * G * R := calc
    _ = C * ((u / l) * (q 0 + l ^ 2 * q 1 + l ^ 4 * q 2)) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTilt hC) hR
  have hPair : A * s.localGridPairEnergyMean base l I ≤ (A / κ) * U :=
    (mul_le_mul_of_nonneg_left (s.localGridPairEnergyMean_le_pairEnergyMean hEnergy base l I) hA).trans_eq (by
      dsimp only [U, κ]
      rw [s.rescaledEnergyAboveKinetic_eq_pairEnergyMean hEnergy, ← mul_assoc, div_mul_cancel₀ _ hκ.ne'])
  have hEnergyCoeff : (A / κ) * U + (B + C * G) * R ≤ K * (R + U) := by
    have hA' : 0 ≤ A / κ := div_nonneg hA hκ.le
    have hCG : 0 ≤ C * G := mul_nonneg hC hG
    have hKU : A / κ ≤ K := by dsimp only [K]; linarith only [hB, hCG]
    have hKR : B + C * G ≤ K := by dsimp only [K]; linarith only [hA']
    calc
      _ ≤ K * U + K * R := add_le_add (mul_le_mul_of_nonneg_right hKU hU)
        (mul_le_mul_of_nonneg_right hKR hR)
      _ = _ := by ring
  have hg := hGrid L base I hL hl hu (hu'.trans (min_le_left _ _)) hul hRad hβ hm hFit v hProfile s hEnergy
  change (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤ A * s.localGridPairEnergyMean base l I +
    B * (R + D * u ^ 2 * V) + (C * u / l) * ((D₀ + l ^ 2 * D₁ + l ^ 4 * D₂) * V +
      (q 0 + l ^ 2 * q 1 + l ^ 4 * q 2) * R) at hg
  have hMulti : (u / l ^ 3) * s.localGridMultipleCountMean base l I ≤ K * (R + U) + W * (u / l ^ 6) * V := by
    dsimp only [W]
    linarith only [hg, hPair, hEnergyCoeff, hConst, hDefect, hQuadratic]
  have hOcc : (1 / 8 : ℝ) * s.meanParticles - V / l ^ 3 ≤ s.localGridMultipleCountMean base l I := by
    simpa only [one_div, inv_mul_eq_div] using hCount
  have hFree : s.rescaledFreeEnergy (hβ₀.trans_le hβ) + massiveIdealLogPartition L β m / β =
      R + U - m * s.meanParticles := by
    dsimp only [R, U]
    rw [s.massiveReferenceDefect_add_energyAboveKinetic (hβ₀.trans_le hβ) hEnergy]
    ring
  exact highDensity_freeEnergy_bound_of_multipleOccupancy hu hl hK hOcc hMulti hFree

/-- The actual canonical Gibbs state supplies the grid count and reference
defect inputs to the high-density bound in every positive-partition sector. -/
theorem exists_highDensity_canonicalFreeEnergy_bound
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ a C u₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ (b : Box) (v : Interaction) {l u β m : ℝ} (hβ : β₀ ≤ β),
      1 ≤ b.side.val → 0 < l → l ≤ 1 → 14 * l ≤ b.side.val → 0 < u → u ≤ u₀ → u ≤ l ^ 2 →
      u * R₀ ≤ l / 2 → 0 < m → LocalTorusComparisonProfile v f u R₀ →
      let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹,
        inv_pos.mpr (mul_pos (hβ₀.trans_le hβ) rescaledKineticCoefficient_pos)⟩
      0 < interactionPartitionFunction b v T →
      (a * (u / l ^ 3) - m) * (b.particles : ℝ) - C * (u / l ^ 6) * b.volume ≤
        rescaledKineticCoefficient * canonicalFreeEnergy b v T + massiveIdealLogPartition b.side β m / β := by
  obtain ⟨a, C, u₀, ha, hC, hu₀, hBound⟩ := exists_highDensity_fockSpectralFreeEnergy_bound f hf hf₀ hM hSupp hPos hβ₀
  refine ⟨a, C, u₀, ha, hC, hu₀, ?_⟩
  intro b v l u β m hβ hL hl hl₁ hPack hu hu' hul₂ hRad hm hProfile T hZ
  have hβ' := hβ₀.trans_le hβ
  have hTrial : ∃ s : SectorSpectralTrial b v, s.translationInvariantSpatialMeans ∧
      s.energy - T.val * s.entropy = canonicalFreeEnergy b v T := by
    cases v with
    | bounded w =>
      exact ⟨canonicalBoundedSectorTrial b w T,
        (canonicalBoundedSectorTrial b w T).translationInvariantSpatialMeans_of_waveCovariance
          (canonicalBoundedSectorTrial_waveCovariance b w T),
        canonicalBoundedSectorTrial_energy_sub_entropy b w T⟩
    | hardSphere r =>
      exact ⟨canonicalHardSphereSectorTrial b r T hZ,
        (canonicalHardSphereSectorTrial b r T hZ).translationInvariantSpatialMeans_of_waveCovariance
          (canonicalHardSphereSectorTrial_waveCovariance b r T hZ),
        canonicalHardSphereSectorTrial_energy_sub_entropy b r T hZ⟩
  obtain ⟨s, hSpatial, hCanonical⟩ := hTrial
  have hInv : s.asFockTrial.translationInvariantSpatialMeans := by
    intro n hn
    have hn' : n = b.particles := by by_contra hne; simp [hne] at hn
    subst n
    simpa only [s.asFockTrial_sector] using hSpatial
  obtain ⟨base, I, hFit, hCount⟩ := s.asFockTrial.exists_gridMultipleCount_lower_bound hInv hl hPack
  have hEnergy := s.asFockTrial_weightedSectorEnergy_summable
  have hGapPos (k : Mode) : 0 < idealModeGap b.side β m k := mul_pos hβ'
    (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
  have hGap (k : Mode) : idealModeGap b.side β m k ≤
      (β * rescaledKineticCoefficient) * momentumNorm b.side k ^ 2 + β * m := by
    unfold idealModeGap
    exact le_of_eq (by ring)
  have hReference := div_nonneg (s.asFockTrial.idealEntropyDefect_nonneg T hEnergy
    (idealModeGap b.side β m) hGapPos (summable_massiveIdealModeWeight b.side hβ' m) hGap) hβ'.le
  have h := hBound b.side base I hβ hL hl hl₁ hu hu' hul₂ hRad hm hFit v hProfile s.asFockTrial hEnergy hReference hCount
  have hFree : s.asFockTrial.rescaledFreeEnergy hβ' = rescaledKineticCoefficient * canonicalFreeEnergy b v T := by
    rw [s.asFockTrial_rescaledFreeEnergy, ← hCanonical]
  simpa only [s.asFockTrial_meanParticles, Box.volume, hFree] using h

end
end BoseEinstein
