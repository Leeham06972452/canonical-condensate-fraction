import BoseEinstein.ExchangeCoarseBothInteractionsActualOrdered

/-! Uniform cold bounded quarter density caps from the true upper exchange. -/
namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting OAI.HardSphere
open scoped Topology
noncomputable section

/-- A wider cap also controls the same physical bath on a smaller chart. -/
theorem BoundedQuarterWideDensityCaps.mono_distance {b : Box} {a : BoundedRepulsion} {T : Temperature}
    {n : ℕ} {S : Finset (Child n)} {ε μ d D A : ℝ} {I : Type*} [Fintype I] {reference : I → Torus b.side}
    (h : BoundedQuarterWideDensityCaps b a T S ε μ D reference A) (hd : d ≤ D) :
    BoundedQuarterWideDensityCaps b a T S ε μ d reference A :=
  ⟨fun j center hCenter ↦ h.1 j center (fun i ↦ (hCenter i).trans hd),
    fun j probe z hProbe hDistance ↦ h.2 j probe z hProbe (fun i x hx ↦ (hDistance i x hx).trans hd)⟩

set_option maxHeartbeats 3800000 in
/-- On every separated balanced layout, the cold bounded quarter fields
have the exact weighted density cap uniformly through the dilute limits. -/
theorem exists_eventually_coldBoundedQuarterWideDensityCaps
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    (radius : ℝ) {B ζ : ℝ} (hB : 0 ≤ B) (hζ : ζ ≤ 1) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := a.canonicalDilation (densityDilationScale (hρ i))
        (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength (.bounded a) (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      ∀ {n : ℕ}, 0 < n → torusMeshWidth b.side n ≤ K → ∀ (S : Finset (Child n)) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      ∀ {I : Type} [Fintype I] [Nonempty I] (reference : I → Torus b.side),
        (Pairwise fun i j ↦ 4 * K < torusDistance b.side (reference i) (reference j)) →
        (S.card : ℝ) ≤ (Fintype.card I : ℝ) * B * (K / torusMeshWidth b.side n) ^ ζ →
        BoundedQuarterWideDensityCaps b w τ S ε μ (radius * K) reference A := by
  let v := Interaction.bounded a
  let M := 108 / rescaledKineticCoefficient
  let c := rescaledKineticCoefficient
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hM : 0 ≤ M := div_nonneg (by norm_num) hc.le
  obtain ⟨D, hD, hExchange⟩ := exists_eventually_canonicalCoarseExchangeAuxiliary v ρ T hρ hρ₀ 0
    ⟨le_rfl, zero_lt_one⟩ hCold
  obtain ⟨p, C, R₀, hp, hp₀, hC, hSupp, hPos, hProfile⟩ := exists_boundedDensityDilation_scatteringLengthProfile a
  obtain ⟨l₀, u₀, A, hl₀, hl₁, hu₀, hA, hCap⟩ :=
    exists_boundedQuarter_balanced_wideDensityCaps_of_auxiliaryDefect p hp hp₀ hC hSupp hPos radius
      (M := M) (R := 2) (ε₀ := 1) zero_lt_one hD (by norm_num) hB zero_le_one hζ
  refine ⟨A, hA, ?_⟩
  let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / (4 * (|R₀| + 1))))
  have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (by positivity))
  have hρZero := hρ₀.mono_right nhdsWithin_le_nhds
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρZero
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρZero le_rfl zero_lt_one hCold
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρZero
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  filter_upwards [hExchange l₀ ⟨hl₀, hl₁.le⟩, hFree, hK.eventually_ge_atTop (1 : ℝ),
    hβ.eventually_ge_atTop (max 1 c), hu.eventually_le_const huSmall]
    with i hiExchange hiFree hiK hiβ hiSmall
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2)
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop
    (4 * densityDilationHealingLength v (hρ i))
  filter_upwards [hiExchange, hiFree, hDensity, hSide] with box hBox hFree hDensity hSide
  intro b w τ K μ n hn hWidth S ε hε hε₁ I _ _ reference hSep hCard
  let u := w.scatteringLength
  have hw : v.densityDilation (hρ i) = .bounded w := rfl
  have huPos : 0 < u := w.scatteringLength_pos
  have hScale : u * K ^ 2 = 1 := by
    change u * (Real.sqrt u)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt huPos.le, mul_inv_cancel₀ huPos.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM huPos.le
  have hμK : μ * K ^ 2 ≤ M := by
    change (M * u) * K ^ 2 ≤ M
    rw [mul_assoc, hScale, mul_one]
  have hu₀' : u ≤ u₀ := hiSmall.trans (min_le_left _ _)
  have hTiny := hiSmall.trans (min_le_right u₀ _)
  have huMesh : u ≤ (l₀ / 2) ^ 2 := hTiny.trans (min_le_left _ _)
  have hTiny' := (le_div_iff₀ (by positivity : 0 < 4 * (|R₀| + 1))).1
    (hTiny.trans (min_le_right ((l₀ / 2) ^ 2) _))
  have huRange : u * R₀ ≤ l₀ / 4 := calc
    _ ≤ u * (|R₀| + 1) := mul_le_mul_of_nonneg_left ((le_abs_self R₀).trans (by linarith)) huPos.le
    _ ≤ _ := by
      change u * (4 * (|R₀| + 1)) ≤ l₀ at hTiny'
      linarith only [hTiny', show u * (4 * (|R₀| + 1)) = 4 * (u * (|R₀| + 1)) by ring]
  have hp' : LocalTorusComparisonProfile (.bounded w) p u R₀ := hProfile (hρ i)
  have hSupport (j : Fin (b.particles + 1)) : canonicalFreeEnergy b (.bounded w) τ - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.bounded w) τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj, hw] at h
  change CanonicalCoarseExchangeAuxiliary D l₀ b (v.densityDilation (hρ i)) τ K μ at hBox
  rw [hw] at hBox
  obtain ⟨grid, hGrid, hGridLo, hGridHi, hAux⟩ := hBox
  let : NeZero grid := ⟨hGrid.ne'⟩
  let H := coldExchangeAuxiliarySide (max 1 K) (zero_lt_one.trans_le (le_max_left 1 K))
  have hH : H.val = 24 * K := by show 24 * max 1 K = 24 * K; rw [max_eq_right hiK]
  have hβ₁ : 1 ≤ τ.val⁻¹ := (le_max_left 1 c).trans hiβ
  have hβC : 1 ≤ τ.val⁻¹ / rescaledKineticCoefficient :=
    (one_le_div hc).2 ((le_max_right 1 c).trans hiβ)
  refine hCap b w H τ hn S hH huPos hu₀' huMesh huRange hβ₁ hβC hSide hiK hGridLo hGridHi hScale
    hμ hμK hε hε₁ hDensity.le hWidth hp' hSupport reference
    (fun x y hxy ↦ (show 2 * torusMeshWidth b.side grid ≤ 4 * K by linarith only [hGridHi]).trans_lt (hSep hxy)) hCard ?_
  intro j U hj hExact
  rw [hExact]
  exact hAux j hj U

end
end BoseEinstein
