import BoseEinstein.WarmQuarterThermalBathLoss
import BoseEinstein.SparseProbeQuarterFieldEnvelope
import BoseEinstein.SparseProbeBalancedRootOffset
import BoseEinstein.SparseProbeBoundedQuarterBathCaps
import BoseEinstein.SparseProbeHardSphereQuarterBathCaps

/-! The local insertion budget is proportional to the exact quarter-cell
volume. A common within-probe offset is enough for the translated density cap. -/

namespace BoseEinstein

open Classical MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OAI.PeriodicCutoff
open scoped ENNReal

open private torusMeshWidth_pos from BoseEinstein.TorusUniformMesh
open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

private theorem lintegral_warmQuarterCommonOffsets_le (L : SideLength) {p : ℕ} (hp : 0 < p)
    (S : Finset (Child p)) {f : Torus L → ℝ≥0∞} (hf : Measurable f) (A : ℝ≥0∞)
    (hSum : ∀ x ∈ box L.val (torusMeshWidth L p / 4 / 2) 0,
      ∑ i : S, f (x + torusMeshCenter L i.val) ≤ (S.card : ℝ≥0∞) * A) :
    let D := coldProbeHalfRegion L S (torusMeshCenter L) (torusMeshWidth L p / 4)
    (∫⁻ x in D, f x) ≤ ENNReal.ofReal ((volume : Measure (Torus L)).real D) * A := by
  intro D
  let r := torusMeshWidth L p
  let V := box L.val (r / 4 / 2) (0 : Torus L)
  let C (i : S) := torusMeshCenter L i.val
  have hr := torusMeshWidth_pos L hp
  have hrl : r ≤ L.val := div_le_self L.property.le (by exact_mod_cast Nat.succ_le_of_lt hp)
  have hV : MeasurableSet V := MeasurableSet.univ_pi (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hVol : volume V = ENNReal.ofReal ((r / 4) ^ 3) := by
    change volume (univ.pi fun j : Fin 3 ↦ Metric.closedBall ((0 : Torus L) j) (r / 4 / 2)) = _
    rw [volume_pi, Measure.pi_pi]
    simp only [AddCircle.volume_closedBall, show (2 : ℝ) * (r / 4 / 2) = r / 4 by ring,
      min_eq_right (show r / 4 ≤ L.val by linarith only [hrl, L.property])]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  have hShift (i : S) : sparseProbeShiftedCore L V (C i) = box L.val (r / 4 / 2) (C i) := by
    ext x
    simp only [sparseProbeShiftedCore, mem_preimage, V, box, mem_univ_pi, Metric.mem_closedBall,
      Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]
  have hD : D = ⋃ i : S, sparseProbeShiftedCore L V (C i) := by
    ext x
    simp only [D, coldProbeHalfRegion, hShift, mem_iUnion, Subtype.exists, exists_prop, C, r]
  have hVolD : ENNReal.ofReal ((volume : Measure (Torus L)).real D) = (S.card : ℝ≥0∞) * volume V := by
    rw [hVol, show (volume : Measure (Torus L)).real D = (S.card : ℝ) * (r / 4) ^ 3 from
      volume_real_coldProbeQuarterCells L hp S, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hLin (i : S) :
      (∫⁻ x in sparseProbeShiftedCore L V (C i), f x) = ∫⁻ x in V, f (x + C i) := by
    rw [← sparseProbe_map_restrict_rootOffset L hV (C i)]
    exact lintegral_map hf (measurePreserving_torus_add_right L (C i)).measurable
  calc
    _ ≤ ∑ i : S, ∫⁻ x in sparseProbeShiftedCore L V (C i), f x := by
      rw [hD]
      simpa only [tsum_fintype] using (lintegral_iUnion_le (μ := volume)
        (fun i : S ↦ sparseProbeShiftedCore L V (C i)) f)
    _ = ∫⁻ x in V, ∑ i : S, f (x + C i) := by
      simp_rw [hLin]
      exact (lintegral_finsetSum _ (fun i _ ↦ hf.comp (measurable_id.add_const (C i)))).symm
    _ ≤ ∫⁻ _ in V, (S.card : ℝ≥0∞) * A :=
      lintegral_mono_ae ((ae_restrict_iff' hV).2 (Filter.Eventually.of_forall hSum))
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, hVolD]; ac_rfl

set_option maxHeartbeats 2500000 in
/-- The weighted bath-contact loss is at most the exact local root mass
times a constant times the cycle duration and microscopic range scale. -/
theorem exists_warmQuarterThermalBathContactLoss_le_of_domination {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      {p : ℕ} (_hp : 0 < p) (S : Finset (Child p)) (strength : ℝ) (q : ℝ≥0∞) (_hq : q ≠ ∞) (n : ℕ)
      (_hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
      {u : ℝ}, 0 < u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 → confinementRange v ≤ u * R₀ →
      let r := torusMeshWidth b.side p
      let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
      let B := b.withParticles (b.particles - (n + 1))
      let w := fun x ↦ strength * D.indicator (1 : Torus b.side → ℝ) x
      let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
      let s := (T.val⁻¹ / 2) / (m : ℝ)
      ∀ A C : ℝ≥0∞,
      (∀ (branch : Bool) (j : Fin m), ∃ density : Torus b.side → ℝ≥0∞, Measurable density ∧
        SFinite ((volume : Measure (Torus b.side)).withDensity density) ∧
        (∀ center : S → Torus b.side,
          (∀ i, torusDistance b.side (torusMeshCenter b.side i.val) (center i) ≤ r / 4) →
          ∀ z, ∑ i, density (z + center i) ≤ (S.card : ℝ≥0∞) * A) ∧
        sparseProbeBathIntensity B v T w q branch (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j) ≤ C • (sparseProbeFreeBathLaw b.side s density false +
            sparseProbeFreeBathLaw b.side s density true)) →
      q * warmQuarterCycleProposalLaw b v T D strength n (warmQuarterThermalBathContactLoss b v T D n) ≤
        ENNReal.ofReal (((volume : Measure (Torus b.side)).real D) / b.volume) *
          (ENNReal.ofReal (2 * u * ((n + 1 : ℕ) * T.val⁻¹)) * (C * (A * K))) := by
  obtain ⟨K, hK, hContact⟩ := exists_warmQuarterThermalLegBinContact_le hR₀
  refine ⟨K, hK, ?_⟩
  intro b v T p hp S strength q hq n hBath u hu hTime hR r D B w m s A C hDom
  let k := n + 1
  let J := ENNReal.ofReal (u ^ 3) * (C * (A * K))
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hw : Measurable w := (measurable_const.indicator hD).const_mul strength
  have hwB (x : Torus b.side) : |w x| ≤ |strength| := by
    by_cases hx : x ∈ D <;> simp [w, hx]
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hBath
  let _ : IsProbabilityMeasure (canonicalStaticFieldTiltedLaw B v T w (-1)) :=
    isProbabilityMeasure_staticFieldTiltedLaw _ (measurable_canonicalStaticFieldOccupation B T hw)
      (abs_canonicalStaticFieldOccupation_le B T hwB) _
  obtain ⟨hm₄, _, hmhi⟩ := sparseProbeWarmBathEvenMesh_bounds hu hTime
  have hm : 0 < m := by change 0 < sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2); omega
  let F (branch : Bool) (i : Fin k) (j : Fin m) := warmQuarterThermalBathBinCost b v T D strength q n branch i j
  have hBin (branch : Bool) (i : Fin k) (j : Fin m) :
      (∫⁻ x in D, F branch i j x) ≤ ENNReal.ofReal ((volume : Measure (Torus b.side)).real D) * J := by
    obtain ⟨density, hDensity, hSFinite, hCap, hBathDom⟩ := hDom branch j
    let _ := hSFinite
    apply lintegral_warmQuarterCommonOffsets_le b.side hp S
      (measurable_warmQuarterThermalBathBinCost b v T D strength q n branch i j hq) J
    intro x hx
    let center (c : S) := x + torusMeshCenter b.side c.val
    have hNear (c : S) : torusDistance b.side (torusMeshCenter b.side c.val) (center c) ≤ r / 4 := by
      apply torusDistance_le_of_mem_coldProbeQuarterCell b.side hp c.val
      apply mem_univ_pi.mpr
      intro a
      have h := mem_univ_pi.mp hx a
      change dist (x a + torusMeshCenter b.side c.val a) (torusMeshCenter b.side c.val a) ≤ r / 4 / 2
      rw [dist_eq_norm, add_sub_cancel_right]
      simpa only [Pi.zero_apply, dist_zero_right] using Metric.mem_closedBall.mp h
    have h := hContact b T (k := k) hu hTime (confinementRange_pos v).le hR branch i j center
      (sparseProbeBathIntensity B v T w q branch (sparseProbePhaseMeshTime m j.castSucc)
        (sparseProbePhaseMeshBathSuffix j)) hDensity ((S.card : ℝ≥0∞) * A) C (hCap center hNear) hBathDom
    exact h.trans_eq (by unfold J; ac_rfl)
  have hCost : (∫⁻ x in D, ∑ branch : Bool, ∑ i : Fin k, ∑ j : Fin m, F branch i j x) ≤
      ENNReal.ofReal ((volume : Measure (Torus b.side)).real D) *
        (ENNReal.ofReal (2 * u * ((k : ℕ) * T.val⁻¹)) * (C * (A * K))) := by
    have hM (branch : Bool) (i : Fin k) (j : Fin m) : Measurable (F branch i j) :=
      measurable_warmQuarterThermalBathBinCost b v T D strength q n branch i j hq
    rw [lintegral_finsetSum _ (fun b _ ↦ Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hM b i j)]
    simp_rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hM _ i j),
      lintegral_finsetSum _ (fun j _ ↦ hM _ _ j)]
    apply (Finset.sum_le_sum (fun b _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hBin b i j)).trans
    have hBound : (2 * (k : ℝ) * (m : ℝ)) * u ^ 3 ≤ 2 * u * ((k : ℕ) * T.val⁻¹) := by
      have hh := (le_div_iff₀ (sq_pos_of_pos hu)).mp hmhi
      have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (k : ℝ) * u by positivity)
      nlinarith only [hk]
    have hMesh : (2 * (k : ℝ≥0∞) * (m : ℝ≥0∞)) * ENNReal.ofReal (u ^ 3) ≤
        ENNReal.ofReal (2 * u * ((k : ℕ) * T.val⁻¹)) := by
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast m,
        show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) from by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hBound
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    unfold J
    calc
      _ = ENNReal.ofReal ((volume : Measure (Torus b.side)).real D) *
          (((2 * (k : ℝ≥0∞) * (m : ℝ≥0∞)) * ENNReal.ofReal (u ^ 3)) * (C * (A * K))) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' hMesh le_rfl)
  refine (warmQuarterThermalBathContactLoss_le_binCosts b v T hD strength q n hBath hm).trans
    ((mul_le_mul' le_rfl hCost).trans_eq ?_)
  rw [← mul_assoc, mul_comm (ENNReal.ofReal b.volume)⁻¹, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos b.volume_pos]

end
end BoseEinstein



