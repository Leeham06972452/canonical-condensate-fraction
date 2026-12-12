import BoseEinstein.CanonicalHusimiLowFieldFourthMoment
import BoseEinstein.CanonicalSelectedHusimiHighCovariance
import BoseEinstein.CanonicalSelectedHusimiLowFourier
import BoseEinstein.CanonicalHusimiFockLift
import BoseEinstein.FockModeControl

/-! # The cold low Husimi field retains the full particle density -/

namespace BoseEinstein

open MeasureTheory Filter Function Set
open scoped ComplexConjugate ENNReal Topology
open private extendLowWeights SectorSpectralTrial.husimiLowFieldMeasure_eq_map
  from BoseEinstein.CanonicalSelectedHusimiLowFieldLaw
open private SectorSpectralTrial.modeProbability_mul_count_summable
  from BoseEinstein.CanonicalSelectedHusimiHighCovariance
open private SectorSpectralTrial.asFockTrial_modeProbability from BoseEinstein.CanonicalHusimiFockLift

noncomputable section

variable {b : Box} {v : Interaction}

/-- The physical simultaneous Husimi field has the low-mode occupation
density plus exactly one vacuum unit per measured low mode and volume. -/
theorem SectorSpectralTrial.integral_husimiLowField_norm_sq_eq
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary) (S T : Finset Mode) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure S T) =
      ((∑' k : Occupation b.particles, s.modeProbability k * (∑ j ∈ S, (k.counts j : ℝ))) + S.card) / b.volume := by
  classical
  let A : Finset Mode := S ∪ T
  let inc : S ↪ A := ⟨fun j ↦ ⟨j.val, Finset.mem_union_left T j.property⟩,
    fun j k h ↦ Subtype.ext (congrArg (fun y : A ↦ y.val) h)⟩
  let D : Finset A := Finset.univ.map inc
  let a := (Real.sqrt b.volume)⁻¹
  let c := extendLowWeights S T (a : ℂ)
  let F (z : A → ℂ) := ∑ j : A, c j * z j
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hD (j : A) : j ∈ D ↔ j.val ∈ S := by
    simp only [D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.property
    · intro hj
      exact ⟨⟨j.val, hj⟩, Subtype.ext rfl⟩
  have hF : Continuous F := continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
  rw [SectorSpectralTrial.husimiLowFieldMeasure_eq_map s]
  change (∫ z : ℂ, ‖z‖ ^ 2 ∂(s.selectedHusimiMeasure A).map F) = _
  have hPointMeas : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
  rw [integral_map hF.measurable.aemeasurable hPointMeas.measurable.aestronglyMeasurable]
  have hPoint (z : A → ℂ) : ‖F z‖ ^ 2 = ‖∑ j : A, conj (z j) * c j‖ ^ 2 := by
    rw [← Complex.norm_conj (F z)]
    simp only [F, map_sum, map_mul]
    congr 2
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [mul_comm, show conj (c j) = c j by
      by_cases hj : j.val ∈ S <;> simp [c, extendLowWeights, hj]]
  rw [integral_congr_ae (Eventually.of_forall hPoint), s.integral_selectedHusimi_linear_norm_sq hs]
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun j _ hj ↦ by
    simp [c, extendLowWeights, (hD j).not.mp hj]), Finset.sum_map]
  have hCI (j : S) : ‖c (inc j)‖ ^ 2 = a ^ 2 := by
    simp [c, extendLowWeights, show (inc j).val ∈ S from j.property, Complex.norm_real, abs_of_nonneg ha]
  simp_rw [hCI, s.integral_selectedHusimi_coordinate_norm_sq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one]
  have hOcc : (∑ j : S, ∑' k : Occupation b.particles, s.modeProbability k * (k.counts (inc j) : ℝ)) =
      ∑' k : Occupation b.particles, s.modeProbability k * ∑ j ∈ S, (k.counts j : ℝ) := by
    rw [← Summable.tsum_finsetSum (fun j _ ↦ SectorSpectralTrial.modeProbability_mul_count_summable s (inc j))]
    refine tsum_congr fun k ↦ ?_
    rw [← Finset.mul_sum]
    change s.modeProbability k * (∑ j : S, (k.counts (j : Mode) : ℝ)) = _
    exact congrArg (s.modeProbability k * ·) (Finset.sum_coe_sort S (fun j ↦ (k.counts j : ℝ)))
  rw [hOcc, add_comm (S.card : ℝ)]
  dsimp only [a]
  rw [inv_pow, Real.sq_sqrt b.volume_pos.le, div_eq_mul_inv, mul_comm]

private theorem occupation_missingLowMode_count_le (n : Occupation b.particles) {r : ℝ} (hr : 0 < r) :
    (b.particles : ℝ) ≤ (∑ j ∈ weylLowModes b.side r, (n.counts j : ℝ)) +
      occupationKineticEnergy b.side n / r ^ 2 := by
  classical
  let S := n.counts.support
  let T := weylLowModes b.side r
  have hN : (b.particles : ℝ) = ∑ k ∈ S, (n.counts k : ℝ) := by
    exact_mod_cast (show (∑ k ∈ S, n.counts k) = b.particles from n.total).symm
  have hA : (∑ j ∈ S.filter (· ∈ T), (n.counts j : ℝ)) ≤ ∑ j ∈ T, (n.counts j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hB : (∑ k ∈ S.filter (· ∉ T), (n.counts k : ℝ)) ≤ occupationKineticEnergy b.side n / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [Finset.sum_mul, occupationKineticEnergy_eq_sum]
    refine (Finset.sum_le_sum (g := fun k ↦ (n.counts k : ℝ) * momentumNorm b.side k ^ 2)
      (fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))).trans ?_
    · have hk' := (Finset.mem_filter.mp hk).2
      exact pow_le_pow_left₀ hr.le (lt_of_not_ge (fun h ↦ hk' ((mem_weylLowModes _ _ _).mpr h))).le 2
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
  rw [hN, ← Finset.sum_filter_add_sum_filter_not S (· ∈ T)]
  exact add_le_add hA hB

private theorem SectorSpectralTrial.asFockTrial_modeExpectation_eq_sector
    (s : SectorSpectralTrial b v) (g : Mode → ℝ) :
    s.asFockTrial.modeExpectation g =
      ∑' k : Occupation b.particles, s.modeProbability k * occupationGapEnergy g k.counts := by
  classical
  let i (k : Occupation b.particles) : GrandOccupation := ⟨b.particles, k⟩
  have hi : Function.Injective i := fun _ _ h ↦ by simpa only [i, Sigma.mk.injEq, heq_eq_eq, true_and] using h
  let F (k : GrandOccupation) := s.asFockTrial.modeProbability k * occupationGapEnergy g k.2.counts
  have hSupp : Function.support F ⊆ range i := by
    rintro ⟨n, k⟩ hk
    have h : n = b.particles := by
      by_contra hn
      exact hk (by simp [F, SectorSpectralTrial.asFockTrial_modeProbability, hn])
    subst n
    exact ⟨k, rfl⟩
  change ∑' k, F k = _
  rw [← hi.tsum_eq hSupp]
  exact tsum_congr fun k ↦ by simp [F, i, SectorSpectralTrial.asFockTrial_modeProbability]

/-- The deficit of the measured low-field density is bounded by the
kinetic density divided by the squared momentum threshold. -/
theorem SectorSpectralTrial.density_sub_husimiLowField_norm_sq_le_kinetic
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary) {r : ℝ} (hr : 0 < r)
    (T : Finset Mode) :
    b.density - (∫ z : ℂ, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure (weylLowModes b.side r) T) ≤
      (s.asFockTrial.modeExpectation (fun k ↦ rescaledKineticCoefficient * momentumNorm b.side k ^ 2) /
        b.volume) / (rescaledKineticCoefficient * r ^ 2) := by
  classical
  let S := weylLowModes b.side r
  let F (k : Occupation b.particles) := s.modeProbability k * ∑ j ∈ S, (k.counts j : ℝ)
  let K (k : Occupation b.particles) := s.modeProbability k * occupationKineticEnergy b.side k
  have hF : Summable F := by
    simp_rw [F, Finset.mul_sum]
    exact summable_sum fun j _ ↦ SectorSpectralTrial.modeProbability_mul_count_summable s j
  have hK : Summable K := s.modeMeanKinetic_le_energy.1
  have hCount : (b.particles : ℝ) ≤ (∑' k, F k) + (∑' k, K k) / r ^ 2 := by
    have hTotal := s.modeProbability_hasSum.mul_right (b.particles : ℝ)
    rw [one_mul] at hTotal
    have hBound := hF.hasSum.add (hK.hasSum.div_const (r ^ 2))
    refine hasSum_le (fun k : Occupation b.particles ↦ ?_) hTotal hBound
    have h := mul_le_mul_of_nonneg_left (occupation_missingLowMode_count_le k hr) (s.modeProbability_nonneg k)
    rw [mul_add, ← mul_div_assoc] at h
    exact h
  have hKinetic : s.asFockTrial.modeExpectation
      (fun k ↦ rescaledKineticCoefficient * momentumNorm b.side k ^ 2) =
        rescaledKineticCoefficient * ∑' k, K k := by
    rw [s.asFockTrial.modeExpectation_const_mul, s.asFockTrial_modeExpectation_eq_sector]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp only [K]
    rw [occupationKineticEnergy_eq_sum]
    rfl
  change (b.particles : ℝ) / b.volume - (∫ z : ℂ, ‖z‖ ^ 2 ∂s.husimiLowFieldMeasure S T) ≤ _
  rw [s.integral_husimiLowField_norm_sq_eq hs, hKinetic]
  have hc : rescaledKineticCoefficient ≠ 0 := rescaledKineticCoefficient_pos.ne'
  have hV : b.volume ≠ 0 := b.volume_pos.ne'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
  rw [show (rescaledKineticCoefficient * (∑' k, K k) / b.volume) /
      (rescaledKineticCoefficient * r ^ 2) = ((∑' k, K k) / r ^ 2) / b.volume by
        field_simp [hc, hV, hr2]]
  have hDivide := div_le_div_of_nonneg_right hCount b.volume_pos.le
  rw [add_div] at hDivide
  rw [add_div]
  linarith only [hDivide, div_nonneg (Nat.cast_nonneg (α := ℝ) S.card) b.volume_pos.le]

/-- In the cold regime the full density is measured in the shrinking
low-momentum block whenever the kinetic density is smaller than the
squared momentum threshold. -/
theorem tendsto_husimiLowField_norm_sq_of_kinetic {ι : Type*} {l : Filter ι}
    {b : ι → Box} {v : ι → Interaction} (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) {ρ : ℝ}
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hK : Tendsto (fun i ↦ ((s i).asFockTrial.modeExpectation
      (fun k ↦ rescaledKineticCoefficient * momentumNorm (b i).side k ^ 2) / (b i).volume) /
      r i ^ 2) l (𝓝 0)) (T : ι → Finset Mode) :
    Tendsto (fun i ↦ ∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (weylLowModes (b i).side (r i)) (T i))
      l (𝓝 ρ) := by
  let L (i : ι) := (b i).side
  let V (i : ι) := (b i).volume
  let S (i : ι) := weylLowModes (L i) (r i)
  let K (i : ι) := (s i).asFockTrial.modeExpectation
    (fun k ↦ rescaledKineticCoefficient * momentumNorm (L i) k ^ 2)
  let F (i : ι) := ∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (S i) (T i)
  let e (i : ι) := (5 * max (r i) (thermalMomentumMesh (L i)) / (2 * Real.pi)) ^ 3
  have hMesh : Tendsto (fun i ↦ thermalMomentumMesh (L i)) l (𝓝 0) := by
    simpa only [thermalMomentumMesh, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hL).const_mul (2 * Real.pi)
  have hNoise : Tendsto e l (𝓝 0) := by
    simpa only [e, max_self, mul_zero, zero_div, zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      (((hr₀.max hMesh).const_mul 5).div_const (2 * Real.pi)).pow 3
  have hErr : Tendsto (fun i ↦ (K i / V i) / (rescaledKineticCoefficient * r i ^ 2)) l (𝓝 0) := by
    simpa only [K, V, L, div_div, mul_comm rescaledKineticCoefficient, mul_assoc, zero_div] using
      hK.div_const rescaledKineticCoefficient
  have hLo : ∀ᶠ i in l, (b i).density - (K i / V i) / (rescaledKineticCoefficient * r i ^ 2) ≤ F i := by
    filter_upwards [hStat] with i hi
    have h := (s i).density_sub_husimiLowField_norm_sq_le_kinetic hi (hr i) (T i)
    change (b i).density - F i ≤ (K i / V i) / (rescaledKineticCoefficient * r i ^ 2) at h
    linarith
  have hHi : ∀ᶠ i in l, F i ≤ (b i).density + e i := by
    filter_upwards [hStat] with i hi
    have h := (s i).integral_husimiLowField_norm_sq_le hi (S i) (T i)
    change F i ≤ ((b i).particles + (S i).card : ℝ) / V i at h
    rw [add_div] at h
    exact h.trans (add_le_add le_rfl (weylLowModes_card_div_volume_le (L i) (r i)))
  change Tendsto F l (𝓝 ρ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hρ.sub hErr) (by simpa only [add_zero] using hρ.add hNoise) hLo hHi

end
end BoseEinstein
