import BoseEinstein.CanonicalSelectedHusimi
import BoseEinstein.LocalStateWeylOccupationPhase
import BoseEinstein.LocalStateWeylStationaryTest

/-!
# Translation invariance of the physical joint Husimi outcomes
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

open private unitPhaseRotation from BoseEinstein.LocalStateIdentificationHusimi

private theorem norm_physicalMomentumCharacter (L : SideLength) (k : Mode) (x : Torus L) :
    ‖physicalMomentumCharacter L k x‖ = 1 := by
  simp only [physicalMomentumCharacter, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private theorem physicalMomentumCharacter_add_mode (L : SideLength) (k l : Mode) (x : Torus L) :
    physicalMomentumCharacter L (k + l) x =
      physicalMomentumCharacter L k x * physicalMomentumCharacter L l x := by
  simp only [physicalMomentumCharacter, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

private theorem physicalMomentumCharacter_nsmul (L : SideLength) (k : Mode) (x : Torus L) (n : ℕ) :
    physicalMomentumCharacter L (n • k) x = physicalMomentumCharacter L k x ^ n := by
  induction n with
  | zero => simp [physicalMomentumCharacter]
  | succ n ih => rw [succ_nsmul, physicalMomentumCharacter_add_mode, ih, pow_succ]

private theorem occupationTotalMomentum_selected {N : ℕ} (S : Finset Mode) (n : Occupation N) :
    occupationTotalMomentum n = (selectedOccupationIndex S n).1.sum (fun k t ↦ t • k) +
      ∑ j : S, ((selectedOccupationIndex S n).2 j : ℕ) • (j.val : Mode) := by
  classical
  let f := n.counts.filter (· ∈ S)
  let g := n.counts.filter (· ∉ S)
  have hSupport : f.support ⊆ S := by
    intro k hk
    change k ∈ (n.counts.filter (fun j ↦ j ∈ S)).support at hk
    rw [Finsupp.support_filter] at hk
    exact (Finset.mem_filter.mp hk).2
  have hsum : f.sum (fun k t ↦ t • k) = ∑ j : S, n.counts j • (j.val : Mode) := by
    rw [Finsupp.sum_of_support_subset f hSupport _ (fun k _ ↦ zero_nsmul k),
      Finset.sum_coe_sort S (fun k ↦ n.counts k • k)]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    simp [f, hk]
  change n.counts.sum (fun k t ↦ t • k) = g.sum (fun k t ↦ t • k) + ∑ j : S, n.counts j • (j.val : Mode)
  rw [← hsum, ← Finsupp.sum_add_index' (fun k ↦ zero_nsmul k) (fun k a d ↦ add_nsmul k a d),
    add_comm g f, Finsupp.filter_add_filter_not]

/-- In the physical torus, each retained outcome rotates by its
character under common spatial translation. -/
def selectedHusimiRotate (L : SideLength) (S : Finset Mode) (x : Torus L) (z : S → ℂ) : S → ℂ :=
  fun j ↦ physicalMomentumCharacter L j x * z j

theorem measurePreserving_husimiCoordinateRotate {J : Type*} [Fintype J]
    (a : J → ℂ) (ha : ∀ j, ‖a j‖ = 1) :
    MeasurePreserving (fun z : J → ℂ ↦ fun j ↦ a j * z j) volume volume := by
  let U (j : J) := unitPhaseRotation (a j) (ha j)
  exact measurePreserving_pi _ _ (fun j ↦ (U j).measurePreserving)

private theorem cuttingTranslationL2_selectedOccupationVector (b : Box) (S : Finset Mode) (x : Torus b.side)
    (q : (Mode →₀ ℕ) × SelectedModeCounts b.particles S) :
    cuttingTranslationL2 b x (selectedOccupationVector b S q).val =
      (physicalMomentumCharacter b.side (q.1.sum (fun k t ↦ t • k)) x *
        ∏ j : S, physicalMomentumCharacter b.side j x ^ (q.2 j : ℕ)) • (selectedOccupationVector b S q).val := by
  by_cases hq : q ∈ range (selectedOccupationIndex S)
  · obtain ⟨n, rfl⟩ := hq
    rw [selectedOccupationVector_index, occupationBasis_apply]
    change cuttingTranslationL2 b x (occupationWave b n) = _
    rw [cuttingTranslationL2_occupationWave, occupationTotalMomentum_selected S n,
      physicalMomentumCharacter_add_mode, physicalMomentumCharacter_sum]
    simp_rw [physicalMomentumCharacter_nsmul]
    rfl
  · rw [selectedOccupationVector_of_not_range b S q hq]
    simp

private theorem cuttingTranslationL2_selectedHusimiAnalyzer (b : Box) (S : Finset Mode)
    (x : Torus b.side) (e : Mode →₀ ℕ) (z : S → ℂ) :
    cuttingTranslationL2 b x (selectedHusimiAnalyzer b S e z).val =
      physicalMomentumCharacter b.side (e.sum (fun k t ↦ t • k)) x •
        (selectedHusimiAnalyzer b S e (selectedHusimiRotate b.side S x z)).val := by
  simp only [selectedHusimiAnalyzer, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [map_smul, cuttingTranslationL2_selectedOccupationVector]
  change _ = _ • (finiteHusimiCoefficient (fun j ↦ (a j : ℕ))
    (fun j : S ↦ physicalMomentumCharacter b.side j x * z j) • _)
  rw [finiteHusimiCoefficient_rotate _ (fun j : S ↦ physicalMomentumCharacter b.side j x)
    (fun j ↦ norm_physicalMomentumCharacter b.side j x) z]
  simp only [smul_smul]
  congr 1
  ring

/-- Rank-one invariance of the normalized canonical spectral density on
its actual position Hilbert space. -/
def SectorSpectralTrial.selectedHusimiWaveStationary {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : Prop :=
  ∀ (x : Torus b.side) (a : ConfigurationL2 b),
    (∑' i, s.weight i * ‖⟪a, cuttingTranslationL2 b x (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2) =
      ∑' i, s.weight i * ‖⟪a, (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2

variable {b : Box} {v : Interaction}

private theorem stationary_analyzing_weight (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (S : Finset Mode) (x : Torus b.side) (e : Mode →₀ ℕ) (z : S → ℂ) :
    (∑' i, s.weight i *
      ‖⟪selectedHusimiAnalyzer b S e (selectedHusimiRotate b.side S x z), formEmbedding b v (s.state i)⟫_ℂ‖ ^ 2) =
      ∑' i, s.weight i * ‖⟪selectedHusimiAnalyzer b S e z, formEmbedding b v (s.state i)⟫_ℂ‖ ^ 2 := by
  let T := cuttingTranslationL2 b x
  let a := (selectedHusimiAnalyzer b S e z).val
  let G (i : s.Index) := (formEmbedding b v (s.state i)).val
  have hh := hs x (T a)
  change (∑' i, s.weight i * ‖⟪T a, T (G i)⟫_ℂ‖ ^ 2) = ∑' i, s.weight i * ‖⟪T a, G i⟫_ℂ‖ ^ 2 at hh
  simp_rw [T.inner_map_map] at hh
  change (∑' i, s.weight i *
    ‖⟪(selectedHusimiAnalyzer b S e (selectedHusimiRotate b.side S x z)).val, G i⟫_ℂ‖ ^ 2) =
      ∑' i, s.weight i * ‖⟪a, G i⟫_ℂ‖ ^ 2
  rw [hh]
  refine tsum_congr (fun i ↦ ?_)
  change _ = s.weight i * ‖⟪cuttingTranslationL2 b x (selectedHusimiAnalyzer b S e z).val, G i⟫_ℂ‖ ^ 2
  rw [cuttingTranslationL2_selectedHusimiAnalyzer, inner_smul_left, norm_mul, Complex.norm_conj,
    norm_physicalMomentumCharacter, one_mul]

private theorem selectedHusimiDensity_eq_tsum_exterior (s : SectorSpectralTrial b v) (S : Finset Mode) (z : S → ℂ) :
    s.selectedHusimiDensity S z = ∑' e : Mode →₀ ℕ, ENNReal.ofReal
      (∑' i, s.weight i * ‖⟪selectedHusimiAnalyzer b S e z, formEmbedding b v (s.state i)⟫_ℂ‖ ^ 2) := by
  simp only [SectorSpectralTrial.selectedHusimiDensity, selectedHusimiVectorDensity, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr (fun e ↦ ?_)
  let a := selectedHusimiAnalyzer b S e z
  let u (i : s.Index) := formEmbedding b v (s.state i)
  let h (i : s.Index) := s.weight i * ‖⟪a, u i⟫_ℂ‖ ^ 2
  have hp (i : s.Index) : 0 ≤ h i := mul_nonneg (s.weight_nonneg i) (sq_nonneg _)
  have hs : Summable h := by
    apply (s.weight_sum.summable.mul_right (‖a‖ ^ 2)).of_nonneg_of_le hp
    intro i
    have hnorm : ‖u i‖ = 1 := s.orthonormal_state.norm_eq_one i
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (s.weight_nonneg i)
    simpa only [hnorm, mul_one] using norm_inner_le_norm (𝕜 := ℂ) a (u i)
  rw [ENNReal.ofReal_tsum_of_nonneg hp hs]
  refine tsum_congr (fun i ↦ ?_)
  exact (ENNReal.ofReal_mul (s.weight_nonneg i)).symm

/-- The actual simultaneous Husimi density is invariant under the
coordinate momentum rotations induced by the physical translations. -/
theorem SectorSpectralTrial.selectedHusimiDensity_rotate (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (S : Finset Mode) (x : Torus b.side) (z : S → ℂ) :
    s.selectedHusimiDensity S (selectedHusimiRotate b.side S x z) = s.selectedHusimiDensity S z := by
  rw [selectedHusimiDensity_eq_tsum_exterior, selectedHusimiDensity_eq_tsum_exterior]
  exact tsum_congr (fun e ↦ congrArg ENNReal.ofReal (stationary_analyzing_weight s hs S x e z))

/-- A density invariant under a measure-preserving map gives an invariant
weighted measure. -/
theorem map_withDensity_of_invariant {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ) {F : X → ℝ≥0∞} (hF : Measurable F)
    (hInv : ∀ z, F (T z) = F z) : (μ.withDensity F).map T = μ.withDensity F := by
  ext Q hQ
  rw [Measure.map_apply hT.measurable hQ,
    withDensity_apply _ (hT.measurable hQ), withDensity_apply _ hQ,
    ← lintegral_indicator (hT.measurable hQ), ← lintegral_indicator hQ]
  rw [← hT.lintegral_comp (hF.indicator hQ)]
  apply lintegral_congr
  intro z
  by_cases hz : T z ∈ Q
  · rw [indicator_of_mem (show z ∈ T ⁻¹' Q from hz), indicator_of_mem hz, hInv z]
  · rw [indicator_of_notMem (show z ∉ T ⁻¹' Q from hz), indicator_of_notMem hz]

/-- Spatial stationarity of the joint Husimi probability measure of
the physical canonical spectral state. -/
theorem SectorSpectralTrial.selectedHusimiMeasure_map_rotate (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (S : Finset Mode) (x : Torus b.side) :
    (s.selectedHusimiMeasure S).map (selectedHusimiRotate b.side S x) = s.selectedHusimiMeasure S := by
  exact map_withDensity_of_invariant
    (measurePreserving_husimiCoordinateRotate (fun j : S ↦ physicalMomentumCharacter b.side j x)
      (fun j ↦ norm_physicalMomentumCharacter b.side j x))
    (s.measurable_selectedHusimiDensity S) (s.selectedHusimiDensity_rotate hs S x)

end
end BoseEinstein
