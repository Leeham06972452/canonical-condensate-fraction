import BoseEinstein.WarmTransportCanonicalSeparationUniform
import BoseEinstein.WarmTransportRoundedPhaseAnchorCap
import BoseEinstein.CanonicalPhysicalWeylInputs

/-! The native ordered close-pair bound on both actual rounded warm cuts. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 1500000 in
/-- For each fixed upper bound on site radius, both actual warm cut
phases satisfy the separation test with arbitrarily small joint error
in the successive dilute and thermodynamic limits. -/
theorem eventually_warmTransportHalfSeparationFail_le_up_to
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let W := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ {r : ℝ}, r ≤ R → ∀ x : Torus B.side,
        (canonicalLoopMeasure B W τ).real {p | WarmTransportHalfSeparationFail B τ r
          (W.scatteringLength ^ (1 / 16 : ℝ)) x p} ≤ ε := by
  let βlim := 4 * Real.pi / (idealTemperature 1 * θ)
  have hβlim : 0 < βlim := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hβLower : ∀ᶠ i in atTop, βlim / 2 ≤ scaledInverseTemperature (ρ i) (T i) :=
    (hβ.eventually_const_lt (half_lt_self hβlim)).mono (fun _ h ↦ h.le)
  have hThermal := (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).1
  have hThermal₁ : θ ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hθ.le hθ₁ (by norm_num)
  have hCap := (eventually_volumeThenDilute ρ).1
    (eventually_canonicalPhysicalWeyl_freeEnergy_inputs v ρ hρ T hρ₀ (half_pos hβlim) hβLower hThermal hThermal₁)
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  obtain ⟨C, hC, hEnergy⟩ := exists_canonicalPhysicalSectorTrial_twoTemperature_le (D := 2) (F := 3)
    (half_pos hβlim) (by norm_num) (by norm_num)
  obtain ⟨s₀, hs₀, hSmall⟩ := exists_warmTransportHalfSeparationFail_le_of_bulkCaps (D := 2) hR hC.le hε
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have hClear : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength ^ (1 / 16 : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 16) (Or.inr (by norm_num))).tendsto.comp hu
    change Tendsto (fun i : ℕ ↦ (v.densityDilation (hρ i)).scatteringLength ^ (1 / 16 : ℝ))
      atTop (𝓝 ((0 : ℝ) ^ (1 / 16 : ℝ))) at h
    rwa [Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] at h
  filter_upwards [hCap, hZ, hClear.eventually_lt_const hs₀] with i hiCap hiZ hiSmall
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_ge_atTop (800 * R)
  filter_upwards [hiCap, hiZ, hSide] with b hbCap hbZ hbSide
  intro B W τ r hr x
  obtain ⟨hβb, hu₀, hu₁, hL, hD, hUpper⟩ := hbCap
  have hHeal : 1 ≤ ((ρ i) ^ (1 / 3 : ℝ) * v.scatteringLength) ^ (-(1 / 2 : ℝ)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁
      (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
  have hBulk := hEnergy B W hβb hu₀ hu₁ (hHeal.trans hL) hD hUpper hbZ
  exact hSmall B W τ hbSide hD hbZ hBulk hr hiSmall.le x

/-- The true same-phase failure probability is uniformly small on every
rounded warm mesh after the mesh scale, dilute, and thermodynamic limits. -/
theorem eventually_roundedWarmPhaseSeparation
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let W := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal B.side.val)
        (site : Fin 3 → Fin mesh.siteCount),
        let r := torusMeshWidth B.side mesh.siteCount
        (canonicalLoopMeasure B W τ).real {p | WarmTransportHalfSeparationFail B τ r
          (W.scatteringLength ^ (1 / 16 : ℝ)) (torusMeshCenter B.side site) p} ≤ ε := by
  have hBase : 0 < base := zero_lt_one.trans hbase
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with nominal hNominal
  let R := (base : ℝ) * nominal
  have hR : 0 < R := mul_pos (Nat.cast_pos.mpr hBase) hNominal
  have hTail := eventually_warmTransportHalfSeparationFail_le_up_to v ρ T hρ hρ₀ hθ hθ₁ hWarm hR hε
  filter_upwards [hTail] with i hi
  filter_upwards [hi] with b hb
  intro B W τ L mesh site r
  have hr : r ≤ R := by
    change torusMeshWidth B.side mesh.siteCount ≤ R
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le
  exact hb hr (torusMeshCenter B.side site)

end
end BoseEinstein
