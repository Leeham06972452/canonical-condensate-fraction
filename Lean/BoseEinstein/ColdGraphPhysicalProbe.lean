import BoseEinstein.CanonicalCloseProbePhysicalHeat
import BoseEinstein.CanonicalColdLocalizedMeshMajorant
import BoseEinstein.ColdGraphStringWitness
import BoseEinstein.SparseFieldSmoothingGaussian

/-! # Heat-kernel estimates for the physical cold probe covers -/

namespace BoseEinstein

open MeasureTheory GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The spatial profile of the bridge majorant on the physical finite cover. -/
def coldCoverGaussianProfile {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t : ℝ) (x : Torus L) : ℝ :=
  Real.exp (-c * coldCoverDistance L R center x ^ 2 / t)

theorem measurable_coldCoverGaussianProfile {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t : ℝ) :
    Measurable (coldCoverGaussianProfile L center R c t) :=
  (((continuous_coldCoverDistance L R center).measurable.pow_const 2).const_mul (-c) |>.div_const t).exp

theorem coldCoverGaussianProfile_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R : ℝ) {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (x : Torus L) :
    coldCoverGaussianProfile L center R c t x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)) ht

/-- The edge used in the positive Gram expansion, with the physical
bridge charge included on every selected edge. -/
def coldCoverGraphKernel {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t h : ℝ) (q : ℝ≥0∞)
    (p : Torus L × Torus L) : ℝ≥0∞ :=
  q * ENNReal.ofReal (coldLocalizedHeatKernel L h
    (coldCoverGaussianProfile L center R c t) p.1 p.2)

theorem measurable_coldCoverGraphKernel {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t h : ℝ) (q : ℝ≥0∞) :
    Measurable (coldCoverGraphKernel L center R c t h q) := by
  let ψ := coldCoverGaussianProfile L center R c t
  have hψ : Measurable (fun x ↦ Real.sqrt (ψ x)) :=
    Real.continuous_sqrt.measurable.comp (measurable_coldCoverGaussianProfile L center R c t)
  exact ((((hψ.comp measurable_fst).mul (measurable_freeTorusHeatKernel L (h + h)).ennreal_toReal).mul
    (hψ.comp measurable_snd)).ennreal_ofReal).const_mul q

theorem coldCoverGraphKernel_symm {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t h : ℝ) (q : ℝ≥0∞) (x y : Torus L) :
    coldCoverGraphKernel L center R c t h q (x, y) = coldCoverGraphKernel L center R c t h q (y, x) := by
  unfold coldCoverGraphKernel coldLocalizedHeatKernel
  rw [freeTorusHeatKernel_symm L (h + h) x y]
  congr 2
  ring

private theorem sqrt_coldCoverGaussianProfile {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t : ℝ) (x : Torus L) :
    Real.sqrt (coldCoverGaussianProfile L center R c t x) =
      coldCoverGaussianProfile L center R (c / 2) t x := by
  unfold coldCoverGaussianProfile
  rw [show -c * coldCoverDistance L R center x ^ 2 / t =
    (-(c / 2) * coldCoverDistance L R center x ^ 2 / t) * 2 by ring,
    Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]

/-- The heat row has mass one. The one remaining spatial factor is
bounded by the sparse exponential envelope on the actual torus. -/
theorem lintegral_coldCoverGraphKernel_row_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) {c K t r h : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (hh : 0 < h)
    (htK : t ≤ K * r ^ 2) (B : ℝ) (q : ℝ≥0∞) (x : Torus L) :
    (∫⁻ y, coldCoverGraphKernel L center (B * r) c t h q (x, y)) ≤
      (q * ENNReal.ofReal (Real.exp (B + 1 / (4 * ((c / 2) / K))))) * sparseTorusEnvelope L r center x := by
  let ψ := coldCoverGaussianProfile L center (B * r) c t
  have hψ : ∀ y, ψ y ≤ 1 := coldCoverGaussianProfile_le_one L center _ hc.le ht.le
  have hU : Measurable (fun y ↦ ENNReal.ofReal (coldLocalizedHeatKernel L h ψ x y)) := by
    let f (y : Torus L) := (x, y)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def, f, coldCoverGraphKernel, one_mul, ψ] using
      (measurable_coldCoverGraphKernel L center (B * r) c t h 1).comp hf
  change (∫⁻ y, q * ENNReal.ofReal (coldLocalizedHeatKernel L h ψ x y)) ≤ _
  rw [lintegral_const_mul _ hU, mul_assoc]
  apply mul_le_mul' le_rfl
  refine (lintegral_coldLocalizedHeatKernel_row_le L hh ψ hψ x).trans ?_
  rw [show ψ = coldCoverGaussianProfile L center (B * r) c t from rfl, sqrt_coldCoverGaussianProfile]
  exact coldCoverGaussian_le_sparseTorusEnvelope L center (half_pos hc) hK ht hr htK B x

theorem lintegral_coldCoverGraphKernel_col_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) {c K t r h : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (hh : 0 < h)
    (htK : t ≤ K * r ^ 2) (B : ℝ) (q : ℝ≥0∞) (y : Torus L) :
    (∫⁻ x, coldCoverGraphKernel L center (B * r) c t h q (x, y)) ≤
      (q * ENNReal.ofReal (Real.exp (B + 1 / (4 * ((c / 2) / K))))) * sparseTorusEnvelope L r center y := by
  refine le_trans ?_ (lintegral_coldCoverGraphKernel_row_le L center hc hK ht hr hh htK B q y)
  exact (lintegral_congr fun x ↦ coldCoverGraphKernel_symm L center (B * r) c t h q x y).le

/-- The one-edge ring mass is the heat return value times the exact
Gaussian cover mass. -/
theorem lintegral_coldCoverGraphKernel_diagonal {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R c t : ℝ) {h : ℝ} (hh : 0 < h) (q : ℝ≥0∞) :
    (∫⁻ x, coldCoverGraphKernel L center R c t h q (x, x)) =
      (q * freeTorusHeatKernel L (h + h) 0 0) * ∫⁻ x, ENNReal.ofReal (coldCoverGaussianProfile L center R c t x) := by
  let ψ := coldCoverGaussianProfile L center R c t
  have hDiag (x : Torus L) : freeTorusHeatKernel L (h + h) x x = freeTorusHeatKernel L (h + h) 0 0 := by
    unfold freeTorusHeatKernel
    exact Finset.prod_congr rfl (fun j _ ↦ by rw [sub_self, Pi.zero_apply, sub_self])
  have hEq (x : Torus L) : coldCoverGraphKernel L center R c t h q (x, x) =
      (q * freeTorusHeatKernel L (h + h) 0 0) * ENNReal.ofReal (ψ x) := by
    have hSq : ENNReal.ofReal (Real.sqrt (ψ x)) * ENNReal.ofReal (Real.sqrt (ψ x)) = ENNReal.ofReal (ψ x) := by
      have hNonneg : 0 ≤ ψ x := Real.exp_nonneg _
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← pow_two, Real.sq_sqrt hNonneg]
    unfold coldCoverGraphKernel
    rw [ofReal_coldLocalizedHeatKernel L hh, hDiag]
    change q * (ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L (h + h) 0 0 *
      ENNReal.ofReal (Real.sqrt (ψ x))) = _
    rw [show q * (ENNReal.ofReal (Real.sqrt (ψ x)) * freeTorusHeatKernel L (h + h) 0 0 *
      ENNReal.ofReal (Real.sqrt (ψ x))) = (q * freeTorusHeatKernel L (h + h) 0 0) *
      (ENNReal.ofReal (Real.sqrt (ψ x)) * ENNReal.ofReal (Real.sqrt (ψ x))) by ac_rfl, hSq]
  simp_rw [hEq]
  exact lintegral_const_mul _ (measurable_coldCoverGaussianProfile L center R c t).ennreal_ofReal

theorem lintegral_coldCoverGraphKernel_diagonal_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) {c K t r h : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (hh : 0 < h)
    (htK : t ≤ K * r ^ 2) (B : ℝ) (q : ℝ≥0∞) :
    (∫⁻ x, coldCoverGraphKernel L center (B * r) c t h q (x, x)) ≤
      (q * freeTorusHeatKernel L (h + h) 0 0) * ENNReal.ofReal (Real.exp (B + 1 / (4 * (c / K)))) *
        ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((6 * r) ^ 3)) := by
  rw [lintegral_coldCoverGraphKernel_diagonal L center _ c t hh q, mul_assoc (q * freeTorusHeatKernel L (h + h) 0 0)]
  exact mul_le_mul' le_rfl (lintegral_coldCoverGaussian_le L center hc hK ht hr htK B)

/-- The finite-volume kernel cap uses the same constant for every probe
cover and torus with heat duration at most its squared side. -/
theorem exists_freeTorusHeatKernel_coldGraph_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : SideLength) {s : ℝ}, 0 < s → s ≤ L.val ^ 2 → ∀ x y : Torus L,
      freeTorusHeatKernel L s x y ≤ ENNReal.ofReal (D / (Real.sqrt s) ^ 3) := by
  obtain ⟨D, hD, h⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  refine ⟨D, hD, fun L s hs hL x y ↦ (h L hs hL x y).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem coldCoverGraphKernel_le_heat {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) (center : ι → Torus L) (R : ℝ) {c t h : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hh : 0 < h) (q : ℝ≥0∞) (p : Torus L × Torus L) :
    coldCoverGraphKernel L center R c t h q p ≤ q * freeTorusHeatKernel L (h + h) p.1 p.2 := by
  let ψ := coldCoverGaussianProfile L center R c t
  have hS (x : Torus L) : ENNReal.ofReal (Real.sqrt (ψ x)) ≤ 1 := by
    simpa only [Real.sqrt_one, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (coldCoverGaussianProfile_le_one L center R hc ht x))
  unfold coldCoverGraphKernel
  rw [ofReal_coldLocalizedHeatKernel L hh]
  apply mul_le_mul' le_rfl
  simpa only [one_mul, mul_one] using mul_le_mul' (mul_le_mul' (hS p.1) le_rfl) (hS p.2)

/-- A cut cost charged against the Gaussian cover factor is bounded by
the same physical cut cost on the manuscript's sparse envelope. -/
theorem canonicalCut_coldCoverGaussian_le_sparseEnvelope {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (v : Interaction) (T : Temperature) (center : ι → Torus b.side) {c K t r u : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (hu : 0 ≤ u)
    (htK : t ≤ K * r ^ 2) (B : ℝ) :
    let ψ := coldCoverGaussianProfile b.side center (B * r) c t
    let A := Real.exp (B + 1 / (4 * ((c / 2) / K)))
    (∫⁻ X, ENNReal.ofReal (Real.exp (u * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
      ∂canonicalCutLaw b v T) ≤
      ∫⁻ X, ENNReal.ofReal (Real.exp ((u * A) * cutFieldSum b (sparseTorusEnvelopeReal b.side r center) X))
        ∂canonicalCutLaw b v T := by
  intro ψ A
  have hPoint (x : Torus b.side) : Real.sqrt (ψ x) ≤ A * sparseTorusEnvelopeReal b.side r center x := by
    have hΨ : 0 ≤ sparseTorusEnvelopeReal b.side r center x :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hA : 0 ≤ A := Real.exp_nonneg _
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hΨ)).mp
    rw [ENNReal.ofReal_mul hA, ← sparseTorusEnvelope_eq_ofReal]
    change ENNReal.ofReal (Real.sqrt (coldCoverGaussianProfile b.side center (B * r) c t x)) ≤ _
    rw [sqrt_coldCoverGaussianProfile]
    exact coldCoverGaussian_le_sparseTorusEnvelope b.side center (half_pos hc) hK ht hr htK B x
  apply lintegral_mono
  intro X
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu
  unfold cutFieldSum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hPoint (X i)

/-- In every finite bath sector, all lengths of the actual probe strings
can be summed using a single sparse-field cut bound. The position array
and shifted partition factor stay those of the interacting bath. -/
theorem canonicalCut_coldCoverStringAllocations_le_shifted {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (S : Finset (Fin b.particles → Fin (k + 1))) (center : ι → Torus b.side) {c K t r h q : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (hr : 0 < r) (hh : 0 < h) (htK : t ≤ K * r ^ 2)
    (hq : 0 ≤ q) (hqSmall : q ≤ 1 / 2) (B : ℝ) {ρ D : ℝ≥0∞}
    (hCut : ρ * (∫⁻ X, ENNReal.ofReal (Real.exp
      ((2 * q * Real.exp (B + 1 / (4 * ((c / 2) / K)))) * cutFieldSum b (sparseTorusEnvelopeReal b.side r center) X))
        ∂canonicalCutLaw b v T) ≤ D) :
    let U := coldCoverGraphKernel b.side center (B * r) c t h (ENNReal.ofReal q)
    (ρ * (∫⁻ X, ∑ ℓ ∈ S, ∏ i, MarkedSegment.coldStringRow volume U (X i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ D) ∧
    (ρ * (∫⁻ X, ∑ ℓ ∈ S, ∏ i, MarkedSegment.coldStringCol volume U (X i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ D) := by
  exact MarkedSegment.canonicalCut_coldHeatStringAllocations_le_shifted b v T k S hh
    (measurable_coldCoverGaussianProfile b.side center (B * r) c t)
    (coldCoverGaussianProfile_le_one b.side center (B * r) hc.le ht.le) hq hqSmall
    ((mul_le_mul' le_rfl (canonicalCut_coldCoverGaussian_le_sparseEnvelope b v T center
      hc hK ht hr (mul_nonneg (by norm_num) hq) htK B)).trans hCut)

/-- The positive-time charge for the selected child probes keeps both
the exact shape fraction and the amplitude of the score. -/
theorem exists_bridgeEndpointKernel_physicalThinCloseProbe_le_graphKernel
    {t W : ℝ} (ht : 0 < t) (hW : 0 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Box),
      t ≤ b.side.val ^ 2 → ∀ {m n k : ℕ} (_hm : 0 < m) (hn : 0 < n),
      3 * torusMeshWidth b.side m ≤ W →
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (index : Child n ≃ G) (shape : Finset G)
        (S : Finset (Child k)) [Nonempty S] (R Q : ℝ),
      R + 3 * torusMeshWidth b.side m < Q →
      ∀ (s : Fin 3 → Bool) (offset : Child m → G) (z : ℝ) (e : LabelledEndpoints (b.withParticles 1)),
        bridgeEndpointKernel (b.withParticles 1) (t + t) (fun ω ↦ ENNReal.ofReal
          (Real.exp (closeProbeArcScore b.side (closeChildProbeRegion b.side hn index shape S R s offset)
            (subperiodCutTime t t ht ht) z ω) - 1)) e ≤
          coldCoverGraphKernel b.side (fun i : S ↦ torusMeshCenter b.side i.val)
            Q c (4 * t + 4 * t) (4 * t + 4 * t)
            (ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * C)
            (e.1 0, e.2 0) := by
  obtain ⟨c, hc, C, hC, hProbe⟩ := exists_bridgeEndpointKernel_physicalThinCloseProbe_le_localizedHeat ht hW
  exact ⟨2 * c, by positivity, C, hC, hProbe⟩

/-- The full visitor test uses the same edges, with its exact linear
tilt charge and the cover of the inspected physical mesh sites. -/
theorem exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_graphKernel
    {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C ≠ ∞ ∧ ∀ (b : Box),
      2 * (t + t) ≤ b.side.val ^ 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (S : Finset (Child m)) (hS : S.Nonempty) (center : Child m → Torus b.side),
        (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
        2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m →
        ∀ {E : Set (ConfigurationPath 1 b.side)}, MeasurableSet E →
        ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → ∀ e : LabelledEndpoints (b.withParticles 1),
          letI : Nonempty S := hS.coe_sort
          bridgeEndpointKernel (b.withParticles 1) (t + t)
            (fun ω ↦ ENNReal.ofReal (Real.exp (z * testedMeshVisitorWeight S center R q η E ω) - 1)) e ≤
            coldCoverGraphKernel b.side (fun i : S ↦ center i.val) (R + 1) c (t + t) (4 * (t + t))
              (ENNReal.ofReal z * C) (e.1 0, e.2 0) :=
  exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_coverHeat ht hη

end
end BoseEinstein
