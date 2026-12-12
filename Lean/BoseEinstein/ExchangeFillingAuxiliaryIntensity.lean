import BoseEinstein.ExchangeFillingScreeningCountsWave
import BoseEinstein.CanonicalExchangeWeightedOccupancy
import BoseEinstein.LocalStateTranslation

/-! The exact first intensity of the actual stationary auxiliary Fock trial. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem exchangeSector_waveMass_hasSum {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) :
    HasSum (fun i ↦ s.weight i * ‖(formEmbedding b v (s.state i)).val‖ ^ 2) 1 := by
  have hUnit (i : s.Index) : ‖(formEmbedding b v (s.state i)).val‖ = 1 :=
    s.orthonormal_state.norm_eq_one i
  simpa only [hUnit, one_pow, mul_one] using s.weight_sum

/-- The variable-length position law obtained by mixing the spectral
sector position laws with the actual particle-number weights. -/
def FockSpectralTrial.exchangePositionMeasure {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) : Measure (CoherentPositionConfiguration (Torus L)) :=
  Measure.sum fun n ↦
    if hn : 0 < s.numberWeight n then
      ENNReal.ofReal (s.numberWeight n) •
        Measure.map (Sigma.mk n) (s.sector n hn).exchangePositionMeasure
    else 0

instance {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v) :
    IsProbabilityMeasure s.exchangePositionMeasure := by
  constructor
  rw [FockSpectralTrial.exchangePositionMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hTerm (n : ℕ) :
      (if hn : 0 < s.numberWeight n then ENNReal.ofReal (s.numberWeight n) •
        Measure.map (@Sigma.mk ℕ (fun n ↦ Fin n → Torus L) n)
          (s.sector n hn).exchangePositionMeasure else 0) univ =
          ENNReal.ofReal (s.numberWeight n) := by
    by_cases hn : 0 < s.numberWeight n
    · let t := s.sector n hn
      have hOne : t.exchangePositionMeasure univ = 1 := by
        rw [SectorSpectralTrial.exchangePositionMeasure,
          spectralSpatialMeasure_apply t.weight _ t.weight_nonneg (exchangeSector_waveMass_hasSum t).summable
            MeasurableSet.univ]
        simp only [Measure.restrict_univ, integral_lp_norm_sq, (exchangeSector_waveMass_hasSum t).tsum_eq,
          ENNReal.ofReal_one]
      change t.exchangePositionMeasure univ = 1 at hOne
      simp only [dite_eq_left hn, Measure.smul_apply, Measure.map_apply (measurable_coherentPosition_mk n)
        MeasurableSet.univ, preimage_univ, ← show t = s.sector n hn from rfl, hOne, smul_eq_mul, mul_one]
    · simp [dite_eq_right hn, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hn)]
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg s.numberWeight_nonneg s.numberWeight_sum.summable,
    s.numberWeight_sum.tsum_eq, ENNReal.ofReal_one]

private theorem SectorSpectralTrial.lintegral_exchangePositionCount
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (hStat : s.translationInvariantSpatialMeans) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∫⁻ X, localExchangePositionCount Q ⟨b.particles, X⟩ ∂s.exchangePositionMeasure) =
      ENNReal.ofReal (((volume : Measure (Torus b.side)).real Q / b.side.val ^ 3) * (b.particles : ℝ)) := by
  let A (j : Fin b.particles) : Set (Configuration b) := {X | X j ∈ Q}
  let a := (volume : Measure (Torus b.side)).real Q / b.side.val ^ 3
  have hA (j : Fin b.particles) : MeasurableSet (A j) := (measurable_pi_apply j) hQ
  change (∫⁻ X, ∑ j, (A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) X ∂s.exchangePositionMeasure) = _
  rw [lintegral_finsetSum _ (fun j _ ↦ measurable_const.indicator (hA j))]
  have hSingle (j : Fin b.particles) :
      (∫⁻ X, (A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) X ∂s.exchangePositionMeasure) =
        s.exchangePositionMeasure (A j) :=
    lintegral_indicator_one (hA j)
  simp_rw [hSingle]
  have hMeasure (j : Fin b.particles) : s.exchangePositionMeasure (A j) = ENNReal.ofReal a := by
    unfold SectorSpectralTrial.exchangePositionMeasure
    rw [spectralSpatialMeasure_apply s.weight _ s.weight_nonneg (exchangeSector_waveMass_hasSum s).summable (hA j)]
    rw [s.localCoordinateMass_eq hStat j hQ]
  simp only [hMeasure, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg b.particles)]
  congr 1
  exact mul_comm _ _

/-- The actual sector-mixed auxiliary law has constant first intensity
equal to its mean number divided by its torus volume. -/
theorem FockSpectralTrial.lintegral_exchangePositionCount_eq
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    (hStat : s.translationInvariantSpatialMeans) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    (∫⁻ z, localExchangePositionCount Q z ∂s.exchangePositionMeasure) =
      ENNReal.ofReal (s.meanParticles / L.val ^ 3) * volume Q := by
  let a := (volume : Measure (Torus L)).real Q / L.val ^ 3
  have ha : 0 ≤ a := div_nonneg measureReal_nonneg (pow_nonneg L.property.le 3)
  have hMeas : Measurable (localExchangePositionCount Q) := measurable_localExchangePositionCount hQ
  rw [FockSpectralTrial.exchangePositionMeasure, lintegral_sum_measure]
  have hTerm (n : ℕ) :
      (∫⁻ z, localExchangePositionCount Q z ∂
        (if hn : 0 < s.numberWeight n then ENNReal.ofReal (s.numberWeight n) •
          Measure.map (Sigma.mk n) (s.sector n hn).exchangePositionMeasure else 0)) =
        ENNReal.ofReal (a * (s.numberWeight n * (n : ℝ))) := by
    by_cases hn : 0 < s.numberWeight n
    · rw [dite_eq_left hn, lintegral_smul_measure, smul_eq_mul,
        lintegral_map hMeas (measurable_coherentPosition_mk n),
        (s.sector n hn).lintegral_exchangePositionCount (hStat n hn) hQ,
        ← ENNReal.ofReal_mul hn.le]
      congr 1
      change s.numberWeight n * (a * n) = a * (s.numberWeight n * n)
      ring
    · rw [dite_eq_right hn, lintegral_zero_measure, le_antisymm (not_lt.mp hn) (s.numberWeight_nonneg n)]
      simp only [zero_mul, mul_zero, ENNReal.ofReal_zero]
  simp_rw [hTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg ha (mul_nonneg
    (s.numberWeight_nonneg n) (Nat.cast_nonneg n))) (s.number_summable.mul_left a),
    tsum_mul_left]
  have hDensity₀ : 0 ≤ s.meanParticles / L.val ^ 3 := div_nonneg
    (tsum_nonneg fun n ↦ mul_nonneg (s.numberWeight_nonneg n) (Nat.cast_nonneg n)) (pow_nonneg L.property.le 3)
  change ENNReal.ofReal (a * s.meanParticles) = _
  rw [show a * s.meanParticles = (s.meanParticles / L.val ^ 3) * (volume : Measure (Torus L)).real Q by
    dsimp only [a]; ring, ENNReal.ofReal_mul hDensity₀,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The collision cost applies to the physical auxiliary trial with no
separate probabilistic intensity hypothesis. -/
theorem FockSpectralTrial.integral_exchangeCrossCollision_le
    {X : Type*} [MeasurableSpace X] [Nonempty X] {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (hStat : s.translationInvariantSpatialMeans)
    (P : Measure (CoherentPositionConfiguration X)) [SFinite P]
    {W : Set X} (hW : MeasurableSet W) {center : X → Torus L} (hcenter : Measurable center)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hDensity : s.meanParticles / L.val ^ 3 ≤ C)
    (hPhysicalFinite : (∫⁻ x, localExchangePositionCount W x ∂P) ≠ ⊤) :
    let count (p : CoherentPositionConfiguration X × CoherentPositionConfiguration (Torus L)) :=
      (localExchangeCrossCollision (localExchangeCollisionRegion L W center (3 * r)) p).toReal
    Integrable count (P.prod s.exchangePositionMeasure) ∧
      (∫ p, count p ∂P.prod s.exchangePositionMeasure) ≤ 108 * Real.pi * C * r ^ 3 *
        (∫ x, (localExchangePositionCount W x).toReal ∂P) := by
  apply integral_localExchangeCrossCollision_torus_le L P s.exchangePositionMeasure hW hcenter hr hC
    _ hPhysicalFinite
  intro Q hQ
  rw [s.lintegral_exchangePositionCount_eq hStat hQ]
  gcongr

end
end BoseEinstein
