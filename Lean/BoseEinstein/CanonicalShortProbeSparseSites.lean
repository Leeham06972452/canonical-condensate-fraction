import BoseEinstein.CanonicalShortProbeSparseThermalMoment
import BoseEinstein.SparseSiteTorusEnvelope

/-! Sparse physical site growth supplies the Kato hypothesis of the short-cycle moment. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

private theorem ofReal_indicator_le_sparseTorusEnvelope {I : Type*} [Fintype I] (L : SideLength)
    (z : I → Torus L) {r κ q : ℝ} (hr : 0 < r) (D : Set (Torus L))
    (hCover : ∀ x ∈ D, ∃ i, torusDistance L (z i) x ≤ κ * r) (x : Torus L) :
    ENNReal.ofReal (D.indicator (fun _ ↦ q) x) ≤
      ENNReal.ofReal q * ENNReal.ofReal (Real.exp κ) * sparseTorusEnvelope L r z x := by
  by_cases hx : x ∈ D
  · obtain ⟨i, hi⟩ := hCover x hx
    have hI : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp κ) * sparseTorusEnvelope L r z x := by
      calc
        _ ≤ ENNReal.ofReal (Real.exp (κ + (-torusDistance L (z i) x / r))) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          have hDiv : torusDistance L (z i) x / r ≤ κ := (div_le_iff₀ hr).2 hi
          rw [neg_div]
          linarith
        _ ≤ _ := by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
          unfold sparseTorusEnvelope
          exact mul_le_mul' le_rfl (Finset.single_le_sum
            (f := fun j ↦ ENNReal.ofReal (Real.exp (-torusDistance L (z j) x / r)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    rw [indicator_of_mem hx, mul_assoc]
    simpa only [mul_one] using mul_le_mul' (le_rfl (a := ENNReal.ofReal q)) hI
  · rw [indicator_of_notMem hx, ENNReal.ofReal_zero]
    exact zero_le

set_option maxHeartbeats 1000000 in
/-- For physical sparse sites, the smallness test depends on the field
only through its physical strength times the squared probe radius. -/
theorem exists_sparseSites_shortCycleThermalMoment {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν : ℝ} (hν : ν < 1) (κ : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {I : Type} [Fintype I] (b : Box) (v : Interaction) (T : Temperature),
        0 < interactionPartitionFunction b v T → ∀ (z : I → Torus b.side)
        {D : Set (Torus b.side)}, MeasurableSet D →
        ∀ {r K : ℝ}, 0 < r → r ≤ K → 4 * K < b.side.val →
        SparseTorusGrowth b.side z r K C ν →
        (∀ x ∈ D, ∃ i, torusDistance b.side (z i) x ≤ κ * r) →
        ∀ (Q : ℕ) {field : ℝ}, 0 ≤ field →
        ∀ {μ thermal : ℝ},
        (∀ k ≤ b.particles,
          ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
            ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k))) →
        (∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
          (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ≤ thermal →
        ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 / 2 →
        A * ENNReal.ofReal ((field * T.val) * r ^ 2) ≤ ENNReal.ofReal η →
        (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
        mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
          Real.exp (field * ((1 + 2 * η) * (volume : Measure (Torus b.side)).real D) * thermal) := by
  let d := 3 - ν
  let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
  let S := ENNReal.ofReal (Real.exp κ) * (B * ENNReal.ofReal (2 ^ ν))
  let H := 4 * (1 + (d / 2 - 1)⁻¹)
  let A := (1 + bridgeKatoGaussianConstant * S) * ENNReal.ofReal H
  have hd : 2 < d := by dsimp only [d]; linarith
  have hH : 0 ≤ H := by
    have : 0 < d / 2 - 1 := by linarith
    dsimp only [H]
    positivity
  have hBfin : B ≠ ∞ :=
    ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hSfin : S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hBfin ENNReal.ofReal_ne_top)
  have hAfin : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin⟩) ENNReal.ofReal_ne_top
  refine ⟨A, hAfin, ?_⟩
  intro I _ b v T hZ z D hD r K hr hrK hSide hz hCover Q field hfield μ thermal hRatio hThermal η hη₀ hη hSmall hLong
  let q := field * T.val
  have hq : 0 ≤ q := mul_nonneg hfield T.property.le
  obtain ⟨_, hM⟩ := sparseTorusEnvelope_bounds b.side z hr hrK hSide hz
  have hMass (a : Point) (δ : ℝ) (hδr : r ≤ δ) (hδK : δ ≤ K) :
      (∫⁻ x in cube a δ, ENNReal.ofReal (D.indicator (fun _ ↦ q) (katoTorusProjection b.side x))) ≤
        (ENNReal.ofReal q * S) * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d) := by
    let f := sparseTorusEnvelope b.side r z
    let q' := ENNReal.ofReal q * ENNReal.ofReal (Real.exp κ)
    have hf : Measurable (fun x ↦ f (katoTorusProjection b.side x)) :=
      (measurable_sparseTorusEnvelope b.side r z).comp (continuous_katoTorusProjection b.side).measurable
    calc
      _ ≤ ∫⁻ x in cube a δ, q' * f (katoTorusProjection b.side x) :=
        lintegral_mono (fun x ↦ ofReal_indicator_le_sparseTorusEnvelope b.side z hr D hCover _)
      _ = q' * ∫⁻ x in cube a δ, f (katoTorusProjection b.side x) := lintegral_const_mul _ hf
      _ ≤ q' * ((B * ENNReal.ofReal (2 ^ ν)) * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d)) :=
        mul_le_mul' le_rfl (hM a δ hδr hδK)
      _ = _ := by unfold q' S; ac_rfl
  apply mgf_canonicalShortCycleProbeCount_le_of_sparseThermalFraction b v T hZ hD Q hfield
    hRatio hThermal hr (hr.le.trans hrK) hd hη₀ hη (ENNReal.ofReal q * S) hMass _ hLong
  change (ENNReal.ofReal q + bridgeKatoGaussianConstant * (ENNReal.ofReal q * S)) *
    ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) ≤ ENNReal.ofReal η
  calc
    _ = A * ENNReal.ofReal (q * r ^ 2) := by
      rw [show 4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹) = H * r ^ 2 by unfold H; ring,
        ENNReal.ofReal_mul hH, ENNReal.ofReal_mul hq]
      unfold A
      ring
    _ ≤ _ := hSmall

end
end BoseEinstein
