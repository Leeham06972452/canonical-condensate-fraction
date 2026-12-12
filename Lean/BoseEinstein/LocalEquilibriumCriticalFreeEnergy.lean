import BoseEinstein.SharpCanonicalChemicalPotential
import BoseEinstein.SharpFreeEnergyDensityInterpolation
import BoseEinstein.IdealAnnulusInteractingPressure

/-!
# Leading canonical free energy at the critical density

Separated one-particle cells supply the vacuum endpoint for convex interpolation.
The massive ideal reference supplies the canonical lower bound.
-/

namespace BoseEinstein

open Filter Set InformationTheory
open scoped Topology ENNReal

noncomputable section

/-- Packing one particle per separated Dirichlet cell bounds finite-volume
free energy near the vacuum, including the zero-density filter. -/
theorem exists_eventually_canonicalSpecificFreeEnergy_le_linear_near_vacuum
    (v : Interaction) (T : Temperature) :
    ∃ C : ℝ, ∃ a > (0 : ℝ), ∀ d < a,
      ∀ᶠ b in thermodynamic d, canonicalSpecificFreeEnergy b v T ≤ C * b.density := by
  let gap := confinementRange v + 1
  let R : SideLength := ⟨1, zero_lt_one⟩
  let a := 1 / (R.val + gap) ^ 3
  let C := cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T
  have hGap : confinementRange v < gap := lt_add_one _
  have hStep : 0 < R.val + gap := add_pos R.property ((confinementRange_pos v).trans hGap)
  have ha : 0 < a := div_pos zero_lt_one (pow_pos hStep 3)
  refine ⟨C, a, ha, fun d hda ↦ ?_⟩
  have hCount := (tendsto_side_thermodynamic d).eventually
    ((tendsto_order.1 (tendsto_cuttingSlabGrid_card_div_volume (fraction := 1) zero_le_one hStep)).1
      ((d + a) / 2) (show (d + a) / 2 < a by linarith))
  have hDen := (tendsto_order.1 (tendsto_density_thermodynamic d)).2 ((d + a) / 2) (by linarith)
  have hSize := (tendsto_atTop.1 (tendsto_side_thermodynamic d))
    (2 * R.val + confinementRange v + 1)
  filter_upwards [hCount, hDen, hSize] with b hc hn hs
  have hCap : b.particles ≤ Fintype.card (CuttingSlabGrid b.side.val 1 R.val gap) := by
    apply Nat.cast_le.1 ((div_le_div_iff_of_pos_right b.volume_pos).1 ?_)
    exact hn.le.trans hc.le
  have hRSize : R.val ≤ b.side.val / 2 ∧ R.val + confinementRange v < b.side.val :=
    ⟨by linarith only [hs, confinementRange_pos v], by linarith only [hs, R.property]⟩
  have hTrial := cuttingSlabFreeEnergy_le_withReserve (k := 0) (I := fun _ ↦ Unit) b v T
    Fin.elim0 Fin.elim0 Fin.elim0 gap (fun j ↦ j.elim0) (fun j ↦ j.elim0) hGap
    (fun j ↦ j.elim0) Fin.elim0 Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    R 1 b.particles zero_le_one (by simp) hRSize hCap (by simp)
  have hF : canonicalFreeEnergy b v T ≤ (b.particles : ℝ) * C := by
    simpa only [Fin.sum_univ_zero, zero_add] using hTrial.2
  simpa only [canonicalSpecificFreeEnergy, Box.density, mul_div_assoc, mul_comm (b.particles : ℝ) C]
    using div_le_div_of_nonneg_right hF b.volume_pos.le

/-- The separated-cell bound passes to the bulk free energy at all
sufficiently small positive packed densities. -/
theorem exists_canonicalBulkFreeEnergy_le_linear_near_vacuum
    (v : Interaction) (T : Temperature) {D : ℝ} (hPacking : CanonicalPacking v D) :
    ∃ C : ℝ, ∃ a > (0 : ℝ), ∀ d ∈ Ioo 0 D, d < a → canonicalBulkFreeEnergy v T d ≤ C * d := by
  obtain ⟨C, a, ha, hTrial⟩ := exists_eventually_canonicalSpecificFreeEnergy_le_linear_near_vacuum v T
  refine ⟨C, a, ha, fun d hd hda ↦ ?_⟩
  let _ := thermodynamic_neBot hd.1.le
  exact le_of_tendsto_of_tendsto ((canonicalPacking_bulk_limits v T hPacking).2 d hd).1
    ((tendsto_density_thermodynamic d).const_mul C) (hTrial d hda)

/-- Interpolation with the vacuum uses only its one-sided upper bound. -/
theorem canonicalBulkFreeEnergy_le_vacuum_interpolation (v : Interaction) (T : Temperature)
    {D d y : ℝ} (hPacking : CanonicalPacking v D) (hd : 0 < d) (hdy : d < y) (hyD : y < D) :
    canonicalBulkFreeEnergy v T d ≤ (d / y) * canonicalBulkFreeEnergy v T y := by
  obtain ⟨C, a, ha, hVacuum⟩ := exists_canonicalBulkFreeEnergy_le_linear_near_vacuum v T hPacking
  let f := canonicalBulkFreeEnergy v T
  have hConv := (canonicalPacking_bulk_limits v T hPacking).1
  have hy : 0 < y := hd.trans hdy
  have hId : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hZ : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioo 0 D ∧ z < d ∧ z < a := by
    have hUpper := (tendsto_order.1 hId).2 (min d a) (lt_min hd ha)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with z hz hza
    have hzd := hza.trans_le (min_le_left d a)
    exact ⟨⟨hz, hzd.trans (hdy.trans hyD)⟩, hzd, hza.trans_le (min_le_right d a)⟩
  have hInterp : ∀ᶠ z : ℝ in 𝓝[>] 0, f d ≤ (1 - (d - z) / (y - z)) * (C * z) +
      ((d - z) / (y - z)) * f y := by
    filter_upwards [hZ] with z ⟨hz, hzd, hza⟩
    let q := (d - z) / (y - z)
    have hDen : 0 < y - z := sub_pos.2 (hzd.trans hdy)
    have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.2 hzd.le) hDen.le
    have hq₁ : q ≤ 1 := (div_le_iff₀ hDen).2 (by linarith only [hdy])
    have hMean : (1 - q) * z + q * y = d := by
      dsimp only [q]
      field_simp [hDen.ne']
      ring
    have h := hConv.2 hz (show y ∈ Ioo 0 D from ⟨hy, hyD⟩) (sub_nonneg.2 hq₁) hq₀
      (sub_add_cancel 1 q)
    change f ((1 - q) * z + q * y) ≤ (1 - q) * f z + q * f y at h
    rw [hMean] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hVacuum z hz hza) (sub_nonneg.2 hq₁)) le_rfl)
  have hQ : Tendsto (fun z : ℝ ↦ (d - z) / (y - z)) (𝓝[>] 0) (𝓝 (d / y)) := by
    have hNum : Tendsto (fun z : ℝ ↦ d - z) (𝓝[>] 0) (𝓝 d) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := d)).sub hId
    have hDen : Tendsto (fun z : ℝ ↦ y - z) (𝓝[>] 0) (𝓝 y) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := y)).sub hId
    exact hNum.div hDen hy.ne'
  have hLim : Tendsto (fun z : ℝ ↦ (1 - (d - z) / (y - z)) * (C * z) +
      ((d - z) / (y - z)) * f y) (𝓝[>] 0) (𝓝 ((d / y) * f y)) := by
    simpa only [mul_zero, zero_add] using ((tendsto_const_nhds (x := 1)).sub hQ).mul
      (hId.const_mul C) |>.add (hQ.mul_const (f y))
  exact ge_of_tendsto hLim hInterp

/-- The critical upper bound follows from supercritical upper bounds at fixed
densities above one. The dilute filter may also carry varying central density. -/
theorem eventually_canonicalBulkFreeEnergy_add_pressure_lt_at_critical
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {d P : ι → ℝ} {D C : ℝ} (hD : 1 < D) (hd : Tendsto d l (𝓝 1))
    (hPacking : ∀ᶠ i in l, CanonicalPacking (v i) D) (hP : ∀ᶠ i in l, P i ≤ C)
    (hUpper : ∀ y ∈ Ioo 1 D, ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      canonicalBulkFreeEnergy (v i) (T i) y + P i < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, canonicalBulkFreeEnergy (v i) (T i) (d i) + P i < ε := by
  intro ε hε
  let M := max C 0 + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_right C 0) zero_lt_one
  have hCM : C ≤ M := (le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)
  let t := min ((D - 1) / 2) (ε / (4 * M))
  let y := 1 + t
  have ht : 0 < t := lt_min (half_pos (sub_pos.2 hD)) (div_pos hε (by positivity))
  have hy : y ∈ Ioo 1 D := ⟨by dsimp only [y]; linarith only [ht], by
    dsimp only [y]
    linarith only [hD, min_le_left ((D - 1) / 2) (ε / (4 * M))]⟩
  have htM : t * M ≤ ε / 4 := by
    have := (le_div_iff₀ (show 0 < 4 * M by positivity)).1 (min_le_right ((D - 1) / 2) (ε / (4 * M)))
    linarith only [this]
  have hypos : 0 < y := zero_lt_one.trans hy.1
  have hLeak : (1 - 1 / y) * M < ε / 2 := by
    have h₁ : 1 - 1 / y = t / y := by dsimp only [y]; field_simp; ring
    rw [h₁, div_mul_eq_mul_div]
    apply (div_lt_iff₀ hypos).2
    have hMul : ε / 2 < ε / 2 * y := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hy.1 (half_pos hε)
    exact (htM.trans_lt (by linarith only [hε])).trans hMul
  have hNear := ((tendsto_order.1 (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hd.div_const y)).mul_const M)).2 (ε / 2) hLeak)
  filter_upwards [hPacking, hP, hd.eventually (Ioo_mem_nhds zero_lt_one hy.1),
    hNear, hUpper y hy (ε / 2) (half_pos hε)] with i hp hpi hdi hi hup
  let q := d i / y
  have hq₀ : 0 ≤ q := div_nonneg hdi.1.le hypos.le
  have hq₁ : q ≤ 1 := (div_le_iff₀ hypos).2 (by simpa only [one_mul] using hdi.2.le)
  have h : canonicalBulkFreeEnergy (v i) (T i) (d i) ≤ q * canonicalBulkFreeEnergy (v i) (T i) y :=
    canonicalBulkFreeEnergy_le_vacuum_interpolation (v i) (T i) hp hdi.1 hdi.2 hy.2
  have hBound := (mul_le_mul_of_nonneg_left hup.le hq₀).trans
    (mul_le_of_le_one_left (half_pos hε).le hq₁)
  have hPressure := mul_le_mul_of_nonneg_left (hpi.trans hCM) (sub_nonneg.2 hq₁)
  change (1 - q) * M < ε / 2 at hi
  calc
    _ ≤ q * canonicalBulkFreeEnergy (v i) (T i) y + P i := add_le_add_left h _
    _ = q * (canonicalBulkFreeEnergy (v i) (T i) y + P i) + (1 - q) * P i := by ring
    _ ≤ ε / 2 + (1 - q) * M := add_le_add hBound hPressure
    _ < ε := by linarith only [hi]

/-- At the critical density the leading bulk excess tends to zero once the
ideal variational lower bound and the supercritical upper bounds are known. -/
theorem tendsto_canonicalBulkFreeEnergy_add_pressure_at_critical
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {d P E : ι → ℝ} {D C : ℝ} (hD : 1 < D) (hd : Tendsto d l (𝓝 1))
    (hPacking : ∀ᶠ i in l, CanonicalPacking (v i) D) (hP : ∀ᶠ i in l, P i ≤ C)
    (hUpper : ∀ y ∈ Ioo 1 D, ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      canonicalBulkFreeEnergy (v i) (T i) y + P i < ε)
    (hLower : ∀ᶠ i in l, -E i ≤ canonicalBulkFreeEnergy (v i) (T i) (d i) + P i)
    (hE : Tendsto E l (𝓝 0)) :
    Tendsto (fun i ↦ canonicalBulkFreeEnergy (v i) (T i) (d i) + P i) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε ↦ ?_,
    eventually_canonicalBulkFreeEnergy_add_pressure_lt_at_critical hD hd hPacking hP hUpper⟩
  filter_upwards [hLower, (tendsto_order.1 hE).2 (-ε) (neg_pos.2 hε)] with i hlo he
  linarith only [hlo, he]

/-- The preceding bulk convergence gives the physical specific free energy
in the successive dilute and thermodynamic limits. -/
theorem eventually_canonicalSpecificFreeEnergy_add_pressure_at_critical
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {d P : ι → ℝ} {D : ℝ} (hD : 1 < D) (hd : Tendsto d l (𝓝 1))
    (hPacking : ∀ᶠ i in l, CanonicalPacking (v i) D)
    (hBulk : Tendsto (fun i ↦ canonicalBulkFreeEnergy (v i) (T i) (d i) + P i) l (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ B in thermodynamic (d i),
      |canonicalSpecificFreeEnergy B (v i) (T i) + P i| < ε := by
  intro ε hε
  filter_upwards [hPacking, hd.eventually (Ioo_mem_nhds zero_lt_one hD),
    Metric.tendsto_nhds.1 hBulk (ε / 2) (half_pos hε)] with i hp hdi hi
  have hThermo := ((canonicalPacking_bulk_limits (v i) (T i) hp).2 (d i) hdi).1.add_const (P i)
  filter_upwards [Metric.tendsto_nhds.1 hThermo (ε / 2) (half_pos hε)] with B hB
  rw [Real.dist_eq, sub_zero] at hi
  rw [Real.dist_eq] at hB
  have hTriangle := (abs_sub_le (canonicalSpecificFreeEnergy B (v i) (T i) + P i)
    (canonicalBulkFreeEnergy (v i) (T i) (d i) + P i) 0)
  simp only [sub_zero] at hTriangle
  exact hTriangle.trans_lt (by linarith only [hi, hB])

/-- Continuum massless ideal pressure in the original kinetic and
temperature normalization of the canonical free energy. -/
def canonicalIdealPressure (T : Temperature) : ℝ :=
  T.val * idealContinuumLogPressure (scaledInverseTemperature 1 T)

/-- The massive ideal variational inequality in the thermodynamic limit.
The density here uses the same length unit as the canonical box. -/
theorem canonicalBulkFreeEnergy_ge_massiveIdealPressure (v : Interaction) (T : Temperature)
    {D d m : ℝ} (hp : CanonicalPacking v D) (hd : d ∈ Ioo 0 D) (hm : 0 < m) :
    let β := scaledInverseTemperature 1 T;
    -T.val * (β * m * d + massiveIdealContinuumLogPressure β m) ≤ canonicalBulkFreeEnergy v T d := by
  let _ := thermodynamic_neBot hd.1.le
  let β := scaledInverseTemperature 1 T
  have hβ : 0 < β := scaledInverseTemperature_pos zero_lt_one T
  have hAdmissible : ∀ᶠ b in thermodynamic d,
      ∀ a, v = .hardSphere a → (hardSphereDomain b a.val).Nonempty := by
    cases v with
    | bounded w => exact Eventually.of_forall fun b a h ↦ by cases h
    | hardSphere a =>
      have hPack : 8 * D * (20 * a.val) ^ 3 ≤ 1 := hp
      have hD : D ≤ ((4 * a.val) ^ 3)⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ (pow_pos (mul_pos (by norm_num) a.property) 3)).2
        have hScaled := mul_le_mul_of_nonneg_left hPack (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        nlinarith only [hScaled]
      exact (eventually_hardSphereDomain_nonempty a.property (hd.2.trans_le hD)).mono fun b hb a' h ↦
        (Interaction.hardSphere.inj h) ▸ hb
  have hFinite : ∀ᶠ b in thermodynamic d,
      -T.val * (β * m * b.density + massiveIdealLogPartition b.side β m / b.volume) ≤
        canonicalSpecificFreeEnergy b v T := by
    filter_upwards [hAdmissible] with b hb
    have hScale : scaledBox (show 0 < (1 : ℝ) from zero_lt_one) b = b := by
      cases b
      simp [scaledBox, densityLength]
    have hGap := (canonicalMeasuredKL_le_freeEnergy_gap b v T (ρ := 1) zero_lt_one hm hb).2
    have hLog : Real.log (interactionPartitionFunction b v T) ≤
        β * m * (b.particles : ℝ) + massiveIdealLogPartition b.side β m := by
      have h := sub_nonneg.1 (ENNReal.toReal_nonneg.trans hGap)
      simpa only [hScale, β] using h
    have hDiv := div_le_div_of_nonneg_right hLog b.volume_pos.le
    rw [add_div, mul_div_assoc] at hDiv
    simpa only [canonicalSpecificFreeEnergy, canonicalFreeEnergy, Box.density, mul_div_assoc]
      using mul_le_mul_of_nonpos_left hDiv (neg_nonpos.2 T.property.le)
  have hIdealLim := tendsto_massiveIdealLogPartition_per_volume d hβ hm
  have hLowerLim := (((tendsto_density_thermodynamic d).const_mul (β * m)).add hIdealLim).const_mul (-T.val)
  exact le_of_tendsto_of_tendsto hLowerLim ((canonicalPacking_bulk_limits v T hp).2 d hd).1 hFinite

/-- Letting the mass tend to zero in the canonical lower bound gives the
massless ideal pressure inequality at every interior packed density. -/
theorem canonicalBulkFreeEnergy_add_idealPressure_nonneg (v : Interaction) (T : Temperature)
    {D d : ℝ} (hp : CanonicalPacking v D) (hd : d ∈ Ioo 0 D) :
    0 ≤ canonicalBulkFreeEnergy v T d + canonicalIdealPressure T := by
  let β := scaledInverseTemperature 1 T
  have hβ : 0 < β := scaledInverseTemperature_pos zero_lt_one T
  apply le_of_forall_pos_le_add
  intro ε hε
  let m := ε / (T.val * β * d)
  have hm : 0 < m := div_pos hε (mul_pos (mul_pos T.property hβ) hd.1)
  have hMass : T.val * (β * m * d) = ε := by
    dsimp only [m]
    field_simp [T.property.ne', hβ.ne', hd.1.ne']
  have hPressure := mul_le_mul_of_nonneg_left (massiveIdealContinuumLogPressure_le hβ hm.le) T.property.le
  have hLower := canonicalBulkFreeEnergy_ge_massiveIdealPressure v T hp hd hm
  change -T.val * (β * m * d + massiveIdealContinuumLogPressure β m) ≤ _ at hLower
  change 0 ≤ canonicalBulkFreeEnergy v T d + T.val * idealContinuumLogPressure β + ε
  rw [mul_add] at hLower
  linarith only [hPressure, hLower, hMass]

/-- The sharp trial upper bounds at fixed supercritical centers suffice
for the leading critical limit through convex interpolation. -/
theorem tendsto_canonicalBulkFreeEnergy_add_idealPressure_at_critical_of_fockDensityUpperBounds
    {ι : Type*} {l : Filter ι} {v : ι → Interaction} {T : ι → Temperature}
    {u b d : ι → ℝ} {D C : ℝ} (hD : 1 < D) (hd : Tendsto d l (𝓝 1))
    (hu : ∀ᶠ i in l, 0 < u i) (hu₀ : Tendsto u l (𝓝 0)) (hb : Tendsto b l (𝓝 1))
    (hPacking : ∀ᶠ i in l, CanonicalPacking (v i) D) (hP : ∀ᶠ i in l, canonicalIdealPressure (T i) ≤ C)
    (hTrial : ∀ y ∈ Ioo 1 D, ∃ η > (0 : ℝ), HasLocalFockDensityUpperBounds l v T u b
      (fun i ↦ canonicalIdealPressure (T i)) (fun _ ↦ y) η) :
    Tendsto (fun i ↦ canonicalBulkFreeEnergy (v i) (T i) (d i) + canonicalIdealPressure (T i)) l (𝓝 0) := by
  refine tendsto_canonicalBulkFreeEnergy_add_pressure_at_critical hD hd hPacking hP ?_ ?_
    (tendsto_const_nhds (x := (0 : ℝ)))
  · intro y hy ε hε
    obtain ⟨η, hη, hTrials⟩ := hTrial y hy
    let A := |localScatteringPolynomial 1 y| + 1
    have hA : localScatteringPolynomial 1 y < A := (le_abs_self _).trans_lt (lt_add_one _)
    have hUpper := eventually_scaled_canonicalBulkFreeEnergy_lt_of_fockDensityUpperBounds hη
      (show y ∈ Ioo 0 D from ⟨zero_lt_one.trans hy.1, hy.2⟩) hu hb tendsto_const_nhds
      (hPacking.mono fun _ h ↦ h.exists_bulk_range) hTrials hA
    have hSmall : Tendsto (fun i ↦ A * u i) l (𝓝 0) := by
      simpa only [mul_zero] using hu₀.const_mul A
    filter_upwards [hu, hUpper, (tendsto_order.1 hSmall).2 ε hε] with i hui hUp_i hSmall_i
    exact ((div_lt_iff₀ hui).1 hUp_i).trans hSmall_i
  · filter_upwards [hPacking, hd.eventually (Ioo_mem_nhds zero_lt_one hD)] with i hp hdi
    simpa only [neg_zero] using canonicalBulkFreeEnergy_add_idealPressure_nonneg (v i) (T i) hp hdi

/-- The massive ideal logarithmic pressure gives an upper bound on the
physical partition function in the successive limits. -/
theorem eventually_canonicalLogPartition_div_scaledVolume_le_idealPressure
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (T : ι → Temperature) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (hm₀ : Tendsto m l (𝓝 0)) {β₀ : ℝ}
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      Real.log (interactionPartitionFunction b v (T i)) / (scaledBox (hρ i) b).volume <
        idealContinuumLogPressure (scaledInverseTemperature (ρ i) (T i)) + ε := by
  intro ε hε
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  have hβm : Tendsto (fun i ↦ β i * m i) l (𝓝 0) := by
    simpa only [mul_zero] using hβ.mul hm₀
  filter_upwards [(tendsto_order.1 hβm).2 (ε / 4) (by positivity),
    eventually_hardSphere_admissible v ρ hρ₀] with i hi hAdmissible
  let B := scaledBox (hρ i)
  have hβpos : 0 < β i := scaledInverseTemperature_pos (hρ i) (T i)
  have hBox := tendsto_scaledBox (hρ i)
  have hPressure := (tendsto_massiveIdealLogPartition_per_volume 1 hβpos (hm i)).comp hBox
  have hIdeal := massiveIdealContinuumLogPressure_le hβpos (hm i).le
  have hCutoff : massiveIdealContinuumLogPressure (β i) (m i) <
      idealContinuumLogPressure (β i) + ε / 2 := hIdeal.trans_lt (lt_add_of_pos_right _ (half_pos hε))
  filter_upwards [hAdmissible, (tendsto_order.1 hPressure).2 _ hCutoff,
    (tendsto_order.1 ((tendsto_density_thermodynamic 1).comp hBox)).2 2 one_lt_two] with b ha hP hD
  have hGap := (canonicalMeasuredKL_le_freeEnergy_gap b v (T i) (hρ i) (hm i) ha).2
  have hLog : Real.log (interactionPartitionFunction b v (T i)) ≤
      β i * m i * (b.particles : ℝ) + massiveIdealLogPartition (B b).side (β i) (m i) :=
    sub_nonneg.1 (ENNReal.toReal_nonneg.trans hGap)
  change (B b).density < 2 at hD
  have hMass : β i * m i * (B b).density ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hD.le (mul_nonneg hβpos.le (hm i).le)).trans (by linarith only [hi])
  have hF := div_le_div_of_nonneg_right hLog (B b).volume_pos.le
  rw [add_div, mul_div_assoc] at hF
  change _ ≤ β i * m i * (B b).density + _ at hF
  change massiveIdealLogPartition (B b).side (β i) (m i) / (B b).volume <
    idealContinuumLogPressure (β i) + ε / 2 at hP
  linarith only [hF, hP, hMass]

/-- At a critical limiting inverse temperature the annular trial and the
massive ideal comparison give the leading physical canonical free energy
in the successive dilute and thermodynamic limits. -/
theorem eventually_rescaled_canonicalFreeEnergy_add_idealPressure_at_critical
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (T : ι → Temperature) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β₀))
    (hCritical : zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let β := scaledInverseTemperature (ρ i) (T i)
      let V := (scaledBox (hρ i) b).volume
      |canonicalFreeEnergy b v (T i) / (β * (T i).val * V) + idealContinuumLogPressure β / β| < ε := by
  intro ε hε
  let m (i : ι) := ρ i
  let η := ε * (β₀ / 4)
  have hη : 0 < η := mul_pos hε (by positivity)
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  have hβNear := (tendsto_order.1 hβ).1 (β₀ / 2) (half_lt_self hβ₀)
  filter_upwards [eventually_canonicalLogPartition_div_scaledVolume_le_idealPressure v ρ hρ hρ₀
    T m hρ hρ₀ hβ η hη, eventually_interactingLogPartition_ge_idealPressure v ρ hρ hρ₀ T
    hβ₀ hβ hCritical η hη, hβNear] with i hu hlo hβi
  filter_upwards [hu, hlo] with b hUp hLo
  let V := (scaledBox (hρ i) b).volume
  have hβpos : 0 < β i := scaledInverseTemperature_pos (hρ i) (T i)
  have hV : 0 < V := (scaledBox (hρ i) b).volume_pos
  let Z := interactionPartitionFunction b v (T i)
  let P := idealContinuumLogPressure (β i)
  change Real.log Z / V < P + η at hUp
  change P ≤ Real.log Z / V + η at hLo
  change β₀ / 2 < β i at hβi
  change |canonicalFreeEnergy b v (T i) / (β i * (T i).val * V) + P / β i| < ε
  have hNorm : canonicalFreeEnergy b v (T i) / (β i * (T i).val * V) + P / β i =
      (P - Real.log Z / V) / β i := by
    unfold canonicalFreeEnergy
    change -(T i).val * Real.log Z / (β i * (T i).val * V) + P / β i = _
    field_simp [(T i).property.ne', hV.ne', hβpos.ne']
    ring
  have hηLess : η < ε * β i := mul_lt_mul_of_pos_left (by linarith only [hβ₀, hβi]) hε
  rw [hNorm, abs_div, abs_of_pos hβpos, div_lt_iff₀ hβpos]
  exact (abs_le.2 ⟨by linarith only [hUp], by linarith only [hLo]⟩).trans_lt hηLess

/-- The critical condition on the ideal density alone determines the
limiting inverse temperature and gives the physical free-energy limit. -/
theorem eventually_rescaled_canonicalFreeEnergy_add_idealPressure_of_idealDensity_tendsto_one
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (T : ι → Temperature)
    (hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))
      l (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ b in thermodynamic (ρ i),
      let β := scaledInverseTemperature (ρ i) (T i)
      let V := (scaledBox (hρ i) b).volume
      |canonicalFreeEnergy b v (T i) / (β * (T i).val * V) + idealContinuumLogPressure β / β| < ε := by
  let β (i : ι) := scaledInverseTemperature (ρ i) (T i)
  let β₀ := zetaThreeHalves ^ (2 / 3 : ℝ)
  have hβpos (i : ι) : 0 < β i := scaledInverseTemperature_pos (hρ i) (T i)
  have hβ₀ : 0 < β₀ := Real.rpow_pos_of_pos zetaThreeHalves_pos _
  change Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) l (𝓝 1) at hb
  have hDiv : Tendsto (fun i ↦ zetaThreeHalves / (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))))
      l (𝓝 zetaThreeHalves) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := zetaThreeHalves)).div hb one_ne_zero
  have hPow := hDiv.rpow_const (p := (2 / 3 : ℝ)) (.inl zetaThreeHalves_pos.ne')
  have hβ : Tendsto β l (𝓝 β₀) := hPow.congr (fun i ↦ by
    have hDen := (Real.rpow_pos_of_pos (hβpos i) (-(3 / 2 : ℝ))).ne'
    have hInv : zetaThreeHalves / (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) =
        (β i ^ (-(3 / 2 : ℝ)))⁻¹ := by
      field_simp [zetaThreeHalves_pos.ne', hDen]
    rw [hInv, ← Real.rpow_neg (hβpos i).le, ← Real.rpow_mul (hβpos i).le]
    norm_num)
  have hCritical : zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    dsimp only [β₀]
    rw [← Real.rpow_mul zetaThreeHalves_pos.le, show (2 / 3 : ℝ) * (-(3 / 2 : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ zetaThreeHalves_pos.ne']
  exact eventually_rescaled_canonicalFreeEnergy_add_idealPressure_at_critical
    v ρ hρ hρ₀ T hβ₀ hβ hCritical

end
end BoseEinstein
