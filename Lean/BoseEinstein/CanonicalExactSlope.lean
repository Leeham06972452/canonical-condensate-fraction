import BoseEinstein.CanonicalVacuumSupportingLine
import BoseEinstein.LocalEquilibriumGlobalSupport
import BoseEinstein.LongProbePartitionRatio
import Mathlib.Topology.Order.Lattice

/-!
# Exact support for canonical sector mixtures

Two minimizing particle sectors at one slope can realize the prescribed
particle number as their mean. The slope and the supporting value are
controlled by the thermodynamic limit.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

private theorem exists_two_sector_support {F : ℕ → ℝ} {S : Finset ℕ} {N : ℕ}
    (hN : N ∈ S) :
    ∃ (μ C : ℝ) (i j : ℕ), i ∈ S ∧ j ∈ S ∧ i ≤ N ∧ N ≤ j ∧
      F i = C + μ * ((i : ℝ) - N) ∧ F j = C + μ * ((j : ℝ) - N) ∧
      ∀ k ∈ S, C + μ * ((k : ℝ) - N) ≤ F k := by
  let leftSet := S.filter (· ≤ N)
  let rightSet := S.filter (N ≤ ·)
  have hNL : N ∈ leftSet := Finset.mem_filter.mpr ⟨hN, le_rfl⟩
  have hNR : N ∈ rightSet := Finset.mem_filter.mpr ⟨hN, le_rfl⟩
  let E (μ : ℝ) (k : ℕ) := F k - μ * ((k : ℝ) - N)
  let L (μ : ℝ) := leftSet.inf' ⟨N, hNL⟩ (E μ)
  let R (μ : ℝ) := rightSet.inf' ⟨N, hNR⟩ (E μ)
  have hEL (μ : ℝ) : L μ ≤ F N := by
    simpa [E] using (Finset.inf'_le (f := E μ) hNL)
  have hER (μ : ℝ) : R μ ≤ F N := by
    simpa [E] using (Finset.inf'_le (f := E μ) hNR)
  have hCont (k : ℕ) : Continuous (fun μ : ℝ ↦ E μ k) := by
    unfold E
    fun_prop
  have hLC : Continuous L := Continuous.finset_inf'_apply ⟨N, hNL⟩ (fun k _ ↦ hCont k)
  have hRC : Continuous R := Continuous.finset_inf'_apply ⟨N, hNR⟩ (fun k _ ↦ hCont k)
  let M := ∑ k ∈ S, |F k - F N|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hBound (k : ℕ) (hk : k ∈ S) : F N - F k ≤ M := by
    rw [← neg_sub]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun k ↦ |F k - F N|) (fun _ _ ↦ abs_nonneg _) hk)
  have hLeft : F N ≤ L M := by
    apply Finset.le_inf'
    intro k hk
    obtain ⟨hkS, hkN⟩ := Finset.mem_filter.mp hk
    rcases hkN.eq_or_lt with rfl | hlt
    · simp [E]
    have hGap : (1 : ℝ) ≤ (N : ℝ) - k := by
      have hc : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hlt
      rw [Nat.cast_add, Nat.cast_one] at hc
      linarith
    have h := mul_le_mul_of_nonneg_left hGap hM
    dsimp only [E]
    linarith only [h, hBound k hkS]
  have hRight : F N ≤ R (-M) := by
    apply Finset.le_inf'
    intro k hk
    obtain ⟨hkS, hkN⟩ := Finset.mem_filter.mp hk
    rcases hkN.eq_or_lt with rfl | hlt
    · simp [E]
    have hGap : (1 : ℝ) ≤ (k : ℝ) - N := by
      have hc : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlt
      rw [Nat.cast_add, Nat.cast_one] at hc
      linarith
    have h := mul_le_mul_of_nonneg_left hGap hM
    dsimp only [E]
    linarith only [h, hBound k hkS]
  obtain ⟨μ, _, hμ⟩ := intermediate_value_Icc (show -M ≤ M by linarith)
    (hLC.sub hRC).continuousOn
    (show (0 : ℝ) ∈ Icc (L (-M) - R (-M)) (L M - R M) from
      ⟨sub_nonpos.mpr ((hEL _).trans hRight), sub_nonneg.mpr ((hER _).trans hLeft)⟩)
  have hEq : L μ = R μ := sub_eq_zero.mp hμ
  obtain ⟨i, hi, hiE⟩ := Finset.exists_mem_eq_inf' ⟨N, hNL⟩ (E μ)
  obtain ⟨j, hj, hjE⟩ := Finset.exists_mem_eq_inf' ⟨N, hNR⟩ (E μ)
  obtain ⟨hiS, hiN⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjS, hjN⟩ := Finset.mem_filter.mp hj
  change L μ = E μ i at hiE
  change R μ = E μ j at hjE
  refine ⟨μ, L μ, i, j, hiS, hjS, hiN, hjN, ?_, ?_, ?_⟩
  · dsimp only [E] at hiE
    linarith only [hiE]
  · dsimp only [E] at hjE
    linarith only [hEq, hjE]
  intro k hk
  rcases le_total k N with hkN | hkN
  · have h : L μ ≤ E μ k := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hk, hkN⟩)
    dsimp only [E] at h
    linarith only [h]
  · have h : R μ ≤ E μ k := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hk, hkN⟩)
    dsimp only [E] at h
    linarith only [h, hEq]

/-- For any positive sector weights, one fugacity gives maximizing sectors
whose particle numbers bracket the prescribed reference number. This also
applies when the weights include a field-dependent enhancement. -/
theorem exists_longProbeSectorActivity_maximizing_pair {Y : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    {S : Finset ℕ} {N : ℕ} (hN : N ∈ S) (hY : ∀ k ∈ S, 0 < Y k) :
    ∃ (μ : ℝ) (i j : ℕ), i ∈ S ∧ j ∈ S ∧ i ≤ N ∧ N ≤ j ∧
      longProbeSectorActivity β μ Y i = longProbeSectorActivity β μ Y j ∧
      ∀ k ∈ S, longProbeSectorActivity β μ Y k ≤ longProbeSectorActivity β μ Y i := by
  let F (k : ℕ) := -Real.log (Y k)
  obtain ⟨q, C, i, j, hi, hj, hiN, hjN, hiC, hjC, hSupport⟩ :=
    exists_two_sector_support (F := F) hN
  let μ := q / β
  have hCoeff : β * μ = q := by
    rw [show μ = q / β from rfl, ← mul_div_assoc, mul_div_cancel_left₀ _ hβ.ne']
  have hRead (k : ℕ) (hk : k ∈ S) :
      longProbeSectorActivity β μ Y k = Real.exp (q * (k : ℝ) - F k) := by
    dsimp only [longProbeSectorActivity, F]
    rw [hCoeff, sub_neg_eq_add, Real.exp_add, Real.exp_log (hY k hk)]
  refine ⟨μ, i, j, hi, hj, hiN, hjN, ?_, ?_⟩
  · rw [hRead i hi, hRead j hj]
    congr 1
    linarith only [hiC, hjC]
  intro k hk
  rw [hRead k hk, hRead i hi, Real.exp_le_exp]
  linarith only [hSupport k hk, hiC]

private theorem exists_two_sector_mixture {F : ℕ → ℝ} {i j N : ℕ} {C μ : ℝ}
    (hiN : i ≤ N) (hjN : N ≤ j)
    (hi : F i = C + μ * ((i : ℝ) - N)) (hj : F j = C + μ * ((j : ℝ) - N)) :
    ∃ w ∈ Icc (0 : ℝ) 1, w * (i : ℝ) + (1 - w) * (j : ℝ) = N ∧
      w * F i + (1 - w) * F j = C := by
  rcases (hiN.trans hjN).eq_or_lt with rfl | hij
  · have h : i = N := le_antisymm hiN hjN
    subst N
    exact ⟨1, right_mem_Icc.mpr zero_le_one, by simp, by simpa using hi⟩
  let w := ((j : ℝ) - N) / ((j : ℝ) - i)
  have hDen : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have hMean : w * (i : ℝ) + (1 - w) * (j : ℝ) = N := by
    dsimp only [w]
    field_simp [hDen.ne']
    ring
  refine ⟨w, ⟨div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjN)) hDen.le, ?_⟩, hMean, ?_⟩
  · exact (div_le_one hDen).mpr (sub_le_sub_left (Nat.cast_le.mpr hiN) _)
  rw [hi, hj]
  calc
    _ = C + μ * (w * (i : ℝ) + (1 - w) * (j : ℝ) - N) := by ring
    _ = C := by rw [hMean, sub_self, mul_zero, add_zero]

private theorem thermodynamic_slope_of_sector_comparisons
    {F : Box → ℝ} {f : ℝ → ℝ} {s D : ℝ} (hD : 1 < D)
    (hDeriv : HasDerivAt f s 1) {μ C : Box → ℝ}
    (hC : Tendsto (fun b ↦ C b / b.volume) (thermodynamic 1) (𝓝 (f 1)))
    (hF : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b ↦ F b / b.volume) (thermodynamic x) (𝓝 (f x)))
    (hCompare : ∀ x ∈ Ioo 0 D, ∀ᶠ b in thermodynamic 1,
      C b + μ b * ((⌊x * b.volume⌋₊ : ℝ) - b.particles) ≤ F (b.withParticles ⌊x * b.volume⌋₊)) :
    Tendsto μ (thermodynamic 1) (𝓝 s) := by
  have hSlope := hasDerivAt_iff_tendsto_slope.mp hDeriv
  have hLeft := hSlope.mono_left (nhdsWithin_mono _
    (show Iio (1 : ℝ) ⊆ {1}ᶜ from fun x hx ↦ by simp [ne_of_lt (show x < 1 from hx)]))
  have hRight := hSlope.mono_left (nhdsWithin_mono _
    (show Ioi (1 : ℝ) ⊆ {1}ᶜ from fun x hx ↦ by simp [ne_of_gt (show 1 < x from hx)]))
  have hBandLeft : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) D :=
    nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one hD)
  have hBandRight : ∀ᶠ x in 𝓝[>] (1 : ℝ), x ∈ Ioo (0 : ℝ) D :=
    nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one hD)
  let Y (x : ℝ) (b : Box) := F (b.withParticles ⌊x * b.volume⌋₊) / b.volume - C b / b.volume
  let A (x : ℝ) (b : Box) := (⌊x * b.volume⌋₊ : ℝ) / b.volume - b.density
  have hA (x : ℝ) (hx : x ∈ Ioo 0 D) :
      Tendsto (A x) (thermodynamic 1) (𝓝 (x - 1)) :=
    (tendsto_floor_span 1 x hx.1.le).sub (tendsto_density_thermodynamic 1)
  have hY (x : ℝ) (hx : x ∈ Ioo 0 D) :
      Tendsto (Y x) (thermodynamic 1) (𝓝 (f x - f 1)) :=
    ((hF x hx).comp (tendsto_box_withParticles_of_density (tendsto_floor_span 1 x hx.1.le))).sub hC
  have hNormalized (x : ℝ) (hx : x ∈ Ioo 0 D) :
      ∀ᶠ b in thermodynamic 1, μ b * A x b ≤ Y x b := by
    filter_upwards [hCompare x hx] with b hb
    have h := div_le_div_of_nonneg_right hb b.volume_pos.le
    rw [add_div, mul_div_assoc, sub_div] at h
    dsimp only [A, Y, Box.density]
    linarith only [h]
  have hQ (x : ℝ) (hx : x ∈ Ioo 0 D) (hx₁ : x ≠ 1) :
      Tendsto (fun b ↦ Y x b / A x b) (thermodynamic 1) (𝓝 (slope f 1 x)) := by
    rw [slope_def_field]
    exact (hY x hx).div (hA x hx) (sub_ne_zero.mpr hx₁)
  apply tendsto_order.2
  constructor
  · intro y hy
    have hSide : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin (s := Iio (1 : ℝ))
    obtain ⟨x, hx₁, hx, hxy⟩ := (hSide.and
      (hBandLeft.and ((tendsto_order.1 hLeft).1 y hy))).exists
    filter_upwards [hNormalized x hx, (tendsto_order.1 (hA x hx)).2 0 (sub_neg.mpr hx₁),
      (tendsto_order.1 (hQ x hx hx₁.ne)).1 y hxy] with b hb hAneg hq
    exact hq.trans_le ((div_le_iff_of_neg hAneg).2 (by simpa only [mul_comm] using hb))
  · intro y hy
    have hSide : ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin (s := Ioi (1 : ℝ))
    obtain ⟨x, hx₁, hx, hxy⟩ := (hSide.and
      (hBandRight.and ((tendsto_order.1 hRight).2 y hy))).exists
    filter_upwards [hNormalized x hx, (tendsto_order.1 (hA x hx)).1 0 (sub_pos.mpr hx₁),
      (tendsto_order.1 (hQ x hx hx₁.ne')).2 y hxy] with b hb hApos hq
    exact ((le_div_iff₀ hApos).2 hb).trans_lt hq

/-- A pair of exactly minimizing canonical sectors can have prescribed mean particle
number. Its affine supporting line is valid on every sector with positive partition
function. The finite-volume slope tends to the bulk chemical potential, and the
mean of the two sector free energies per unit volume tends to the bulk free energy. -/
theorem exists_canonicalExactSlope (v : Interaction) (T : Temperature)
    {D D' a c : ℝ} (hD : 1 < D) (hDD' : D < D') (hPack : CanonicalPacking v D')
    (ha : deriv (canonicalBulkFreeEnergy v T) 1 < a)
    (hCeiling : canonicalBulkFreeEnergy v T 1 <
      (a - deriv (canonicalBulkFreeEnergy v T) 1) * D + deriv (canonicalBulkFreeEnergy v T) 1 - c)
    (hLarge : ∀ᶠ b in thermodynamic 1, ∀ k : ℕ, D < (b.withParticles k).density →
      0 < interactionPartitionFunction (b.withParticles k) v T →
      a * (b.withParticles k).density - c ≤ canonicalSpecificFreeEnergy (b.withParticles k) v T) :
    ∃ μ C : Box → ℝ,
      Tendsto μ (thermodynamic 1) (𝓝 (deriv (canonicalBulkFreeEnergy v T) 1)) ∧
      Tendsto (fun b ↦ C b / b.volume) (thermodynamic 1) (𝓝 (canonicalBulkFreeEnergy v T 1)) ∧
      ∀ᶠ b in thermodynamic 1,
        (∀ k : ℕ, 0 < interactionPartitionFunction (b.withParticles k) v T →
          C b + μ b * ((k : ℝ) - b.particles) ≤ canonicalFreeEnergy (b.withParticles k) v T) ∧
        ∃ (i j : ℕ) (w : ℝ), w ∈ Icc 0 1 ∧ i ≤ b.particles ∧ b.particles ≤ j ∧
          0 < interactionPartitionFunction (b.withParticles i) v T ∧
          0 < interactionPartitionFunction (b.withParticles j) v T ∧
          canonicalFreeEnergy (b.withParticles i) v T = C b + μ b * ((i : ℝ) - b.particles) ∧
          canonicalFreeEnergy (b.withParticles j) v T = C b + μ b * ((j : ℝ) - b.particles) ∧
          w * (i : ℝ) + (1 - w) * (j : ℝ) = b.particles ∧
          w * canonicalFreeEnergy (b.withParticles i) v T +
            (1 - w) * canonicalFreeEnergy (b.withParticles j) v T = C b := by
  classical
  let f := canonicalBulkFreeEnergy v T
  let s := deriv f 1
  let F (b : Box) := canonicalFreeEnergy b v T
  let Band (b : Box) (k : ℕ) :=
    (b.withParticles k).density ≤ D ∧ 0 < interactionPartitionFunction (b.withParticles k) v T
  let Contact (b : Box) (μ C : ℝ) :=
    (∀ k, Band b k → C + μ * ((k : ℝ) - b.particles) ≤ F (b.withParticles k)) ∧
    ∃ (i j : ℕ), Band b i ∧ Band b j ∧ i ≤ b.particles ∧ b.particles ≤ j ∧
      F (b.withParticles i) = C + μ * ((i : ℝ) - b.particles) ∧
      F (b.withParticles j) = C + μ * ((j : ℝ) - b.particles)
  have hOne : (1 : ℝ) ∈ Ioo 0 D' := ⟨zero_lt_one, hD.trans hDD'⟩
  have hLimits := (canonicalPacking_bulk_limits v T hPack).2
  obtain ⟨hConvex, hCompactLimits⟩ :=
    canonicalPacking_bulk_limits_on_Icc v T hPack (zero_lt_one.trans hD) hDD'
  have hApprox (δ : ℝ) (hδ : 0 < δ) := eventually_globalSupportingLine_of_thermodynamic
    (F := F) (allowed := fun b ↦ 0 < interactionPartitionFunction b v T)
    hD.le hδ hConvex (hLimits 1 hOne).2.1 hCompactLimits (hLimits 1 hOne).2.2
    ha.le hCeiling hLarge
  obtain ⟨r, hr, hP⟩ := hPack.exists_bulk_range
  have hPos (d : ℝ) (hd : d ∈ Ioo 0 D') :
      ∀ᶠ b in thermodynamic d, 0 < interactionPartitionFunction b v T := by
    obtain ⟨_, _, hb⟩ := exists_eventually_canonicalSpecificFreeEnergy_bounds v T hr hP hd
    exact hb.mono (fun _ hb ↦ hb.1)
  have hSelf (b : Box) : b.withParticles b.particles = b := by cases b; rfl
  have hRef : ∀ᶠ b in thermodynamic 1, Band b b.particles := by
    filter_upwards [(tendsto_order.1 (tendsto_density_thermodynamic 1)).2 D hD, hPos 1 hOne]
      with b hbd hbZ
    simpa only [Band, hSelf] using And.intro hbd.le hbZ
  have hExists : ∀ᶠ b in thermodynamic 1, ∃ μ C, Contact b μ C := by
    filter_upwards [hRef] with b hb
    let S := (Finset.range (⌊D * b.volume⌋₊ + 1)).filter
      (fun k ↦ 0 < interactionPartitionFunction (b.withParticles k) v T)
    have hMem (k : ℕ) : k ∈ S ↔ Band b k := by
      simp only [S, Band, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        Nat.le_floor_iff (mul_nonneg (zero_le_one.trans hD.le) b.volume_pos.le)]
      rw [← div_le_iff₀ b.volume_pos]
      rfl
    obtain ⟨μ, C, i, j, hi, hj, hiN, hjN, hiE, hjE, hSupport⟩ :=
      exists_two_sector_support (F := fun k ↦ F (b.withParticles k)) ((hMem _).mpr hb)
    exact ⟨μ, C, fun k hk ↦ hSupport k ((hMem k).mpr hk),
      i, j, (hMem i).mp hi, (hMem j).mp hj, hiN, hjN, hiE, hjE⟩
  let μ (b : Box) := if h : ∃ μ C, Contact b μ C then h.choose else 0
  let C (b : Box) := if h : ∃ μ C, Contact b μ C then h.choose_spec.choose else 0
  have hContact : ∀ᶠ b in thermodynamic 1, Contact b (μ b) (C b) := hExists.mono
    (fun b hb ↦ by simpa only [μ, C, dite_eq_left hb] using hb.choose_spec.choose_spec)
  have hCupper : ∀ᶠ b in thermodynamic 1, C b / b.volume ≤ F b / b.volume := by
    filter_upwards [hContact, hRef] with b hb hbr
    have h := hb.1 b.particles hbr
    rw [hSelf, sub_self, mul_zero, add_zero] at h
    exact div_le_div_of_nonneg_right h b.volume_pos.le
  have hClower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ b in thermodynamic 1, F b / b.volume - ε ≤ C b / b.volume := by
    let δ := ε / D
    have hD₀ : 0 < D := zero_lt_one.trans hD
    have hδ : 0 < δ := div_pos hε hD₀
    have hδε : δ * D = ε := div_mul_cancel₀ _ hD₀.ne'
    filter_upwards [hContact, hRef, hApprox δ hδ] with b hb hbr hap
    obtain ⟨i, j, hi, hj, hiN, hjN, hiC, hjC⟩ := hb.2
    have hDiff (k : ℕ) (hk : Band b k) : |(k : ℝ) - b.particles| ≤ D * b.volume := by
      have hk' : (k : ℝ) ≤ D * b.volume := (div_le_iff₀ b.volume_pos).mp hk.1
      have hn' : (b.particles : ℝ) ≤ D * b.volume := (div_le_iff₀ b.volume_pos).mp hbr.1
      exact abs_le.mpr ⟨by linarith only [hn', Nat.cast_nonneg (α := ℝ) k],
        by linarith only [hk', Nat.cast_nonneg (α := ℝ) b.particles]⟩
    have hErr (k : ℕ) (hk : Band b k) : δ * |(k : ℝ) - b.particles| ≤ ε * b.volume := by
      rw [← hδε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDiff k hk) hδ.le
    have hLower : F b - ε * b.volume ≤ C b := by
      rcases le_total (μ b) s with hμ | hμ
      · have hMul := mul_nonneg (sub_nonneg.mpr hμ)
          (sub_nonneg.mpr (Nat.cast_le.mpr hjN : (b.particles : ℝ) ≤ j))
        have hAt : F b + s * ((j : ℝ) - b.particles) - δ * |(j : ℝ) - b.particles| ≤
            F (b.withParticles j) := hap j hj.2
        linarith only [hjC, hMul, hAt, hErr j hj]
      · have hMul := mul_nonneg (sub_nonneg.mpr hμ)
          (sub_nonneg.mpr (Nat.cast_le.mpr hiN : (i : ℝ) ≤ b.particles))
        have hAt : F b + s * ((i : ℝ) - b.particles) - δ * |(i : ℝ) - b.particles| ≤
            F (b.withParticles i) := hap i hi.2
        linarith only [hiC, hMul, hAt, hErr i hi]
    have h := div_le_div_of_nonneg_right hLower b.volume_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ b.volume_pos.ne'] at h
    exact h
  have hBulk : Tendsto (fun b ↦ F b / b.volume) (thermodynamic 1) (𝓝 (f 1)) :=
    (hLimits 1 hOne).1
  have hCLim : Tendsto (fun b ↦ C b / b.volume) (thermodynamic 1) (𝓝 (f 1)) := by
    apply tendsto_order.2
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · let ε := (f 1 - x) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hx)
      have hSide : x + ε < f 1 := by dsimp only [ε]; linarith only [hx]
      filter_upwards [hClower ε hε, (tendsto_order.1 hBulk).1 _ hSide] with b hb hb'
      linarith only [hb, hb']
    · filter_upwards [hCupper, (tendsto_order.1 hBulk).2 x hx] with b hb hb'
      exact hb.trans_lt hb'
  have hμLim : Tendsto μ (thermodynamic 1) (𝓝 s) := by
    refine thermodynamic_slope_of_sector_comparisons hD (hLimits 1 hOne).2.1 hCLim
      (fun x hx ↦ (hLimits x ⟨hx.1, hx.2.trans hDD'⟩).1) (fun x hx ↦ ?_)
    have hR := tendsto_box_withParticles_of_density (tendsto_floor_span 1 x hx.1.le)
    have hZ := hR.eventually (hPos x ⟨hx.1, hx.2.trans hDD'⟩)
    filter_upwards [hContact, hZ] with b hb hbZ
    apply hb.1
    exact ⟨((div_le_iff₀ b.volume_pos).2 (Nat.floor_le (mul_nonneg hx.1.le b.volume_pos.le))).trans hx.2.le, hbZ⟩
  have hSlopeMargin := (tendsto_order.1 hμLim).2 a ha
  have hMargin : ∀ᶠ b in thermodynamic 1, C b / b.volume <
      (a - μ b) * D + μ b * b.density - c := by
    have hLim := hCLim.sub
      (((tendsto_const_nhds (x := a)).sub hμLim).mul_const D
        |>.add (hμLim.mul (tendsto_density_thermodynamic 1)) |>.sub_const c)
    have hNeg : f 1 - ((a - s) * D + s * 1 - c) < 0 := by
      simpa only [mul_one] using (sub_neg.mpr hCeiling)
    exact ((tendsto_order.1 hLim).2 0 hNeg).mono (fun _ hb ↦ sub_neg.mp hb)
  refine ⟨μ, C, hμLim, hCLim, ?_⟩
  filter_upwards [hContact, hSlopeMargin, hMargin, hLarge] with b hb hbμ hbC hbLarge
  obtain ⟨i, j, hi, hj, hiN, hjN, hiC, hjC⟩ := hb.2
  obtain ⟨w, hw, hwN, hwC⟩ :=
    exists_two_sector_mixture (F := fun k ↦ F (b.withParticles k)) hiN hjN hiC hjC
  refine ⟨fun k hk ↦ ?_, i, j, w, hw, hiN, hjN, hi.2, hj.2, hiC, hjC, hwN, hwC⟩
  by_cases hd : (b.withParticles k).density ≤ D
  · exact hb.1 k ⟨hd, hk⟩
  have hd' := lt_of_not_ge hd
  have hMono := mul_le_mul_of_nonneg_left hd'.le (sub_nonneg.mpr hbμ.le)
  have hHigh := hbLarge k hd' hk
  apply (div_le_div_iff_of_pos_right b.volume_pos).1
  rw [add_div, mul_div_assoc, sub_div]
  change C b / b.volume + μ b * ((b.withParticles k).density - b.density) ≤
    canonicalSpecificFreeEnergy (b.withParticles k) v T
  linarith only [hbC, hMono, hHigh]

end
end BoseEinstein
