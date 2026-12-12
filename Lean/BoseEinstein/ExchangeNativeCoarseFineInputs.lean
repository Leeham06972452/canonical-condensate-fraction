import BoseEinstein.ExchangeNativeCoarseFields
import BoseEinstein.ExchangeCoarseMicroAuxiliaryAdapters

/-! The same native coarse exchange data feed the microscopic estimates. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private coordinateDist_meshCenter_le_of_mem_cell from BoseEinstein.SparseProbeGeometry

noncomputable section

/-- The comparison Hamiltonian carried by the auxiliary output of the
native upper exchange. -/
def nativeCoarseAuxiliaryInteraction (v : Interaction) : Interaction :=
  match v with
  | .hardSphere a => .bounded (hardSphereAuxiliaryComparison a.property)
  | .bounded a => .bounded a

/-- Both interactions expose the same standard-grid interface, with no
new requirement on the field or the input spectral trial. -/
theorem CanonicalCoarseExchangeAuxiliary.exists_standardGrid {D nominal : ℝ} {b : Box} {v : Interaction}
    {T : Temperature} {K μ : ℝ} (h : CanonicalCoarseExchangeAuxiliary D nominal b v T K μ)
    (hK : 1 ≤ K) :
    let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
    let β := T.val⁻¹ / rescaledKineticCoefficient
    ∃ m : ℕ, 0 < m ∧ K ≤ torusMeshWidth b.side m ∧ torusMeshWidth b.side m ≤ 2 * K ∧
      ∀ (j : Fin (b.particles + 1)), 0 < j.val → ∀ (U : SectorSpectralTrial (b.withParticles j) v),
        ∀ (hn : 0 < exchangeCoarseMeshSubdivision b.side m nominal) (s : Finset (Child m)), s.Nonempty →
          ExchangeCoarseTranslatedAuxiliary b.side H U.exchangePositionMeasure (nativeCoarseAuxiliaryInteraction v)
            K (U.canonicalExchangeExcess T μ) β v.scatteringLength nominal D 0 s hn := by
  intro H β
  unfold CanonicalCoarseExchangeAuxiliary at h
  simp only [max_eq_right hK] at h
  obtain ⟨m, hm, hLo, hHi, h⟩ := h
  refine ⟨m, hm, hLo, hHi, ?_⟩
  cases v with
  | hardSphere a =>
    intro j hj U hn s hs
    exact (h j hj U).at_standardGrid hn s hs
  | bounded a =>
    intro j hj U hn s hs
    exact (h j hj U).at_standardGrid hn s hs

/-- A coarse count bound for all healing meshes at the exact canonical
excess of each occupied spectral input. -/
def CanonicalExchangeCoarseUpper (D : ℝ) (b : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) : Prop :=
  ∀ {m : ℕ}, 0 < m → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K →
    ∀ (j : Fin (b.particles + 1)), 0 < j.val → ∀ (U : SectorSpectralTrial (b.withParticles j) v)
      (s : Finset (Child m)),
      (∫ X, (localNumber (exchangeCoarseMeshRegion b.side s) X : ℝ) ∂U.exchangePositionMeasure) ≤
        D * ((s.card : ℝ) * torusMeshWidth b.side m ^ 3 + U.canonicalExchangeExcess T μ / v.scatteringLength)

/-- A union of cells on one healing mesh has a uniform cover on another
healing mesh, even when the meshes are not nested. -/
theorem exists_exchangeCoarseMesh_cover_otherGrid (L : SideLength) {m n : ℕ} [NeZero m]
    {K : ℝ} (hWidth : K ≤ torusMeshWidth L m) (hWidth' : torusMeshWidth L m ≤ 2 * K)
    (hOther : torusMeshWidth L n ≤ 2 * K) (s : Finset (Child n)) :
    ∃ c : Finset (Child m), c.card ≤ 344 * s.card ∧
      exchangeCoarseMeshRegion L s ⊆ exchangeCoarseMeshRegion L c := by
  let home (i : Child n) := Classical.choose (exists_mem_torusMeshCell L (NeZero.pos m) (torusMeshCenter L i))
  have hHome (i : Child n) : torusMeshCenter L i ∈ torusMeshCell L (home i) :=
    Classical.choose_spec (exists_mem_torusMeshCell L (NeZero.pos m) (torusMeshCenter L i))
  let image := s.image home
  obtain ⟨c, _, hCard, hCover⟩ := exists_exchangeCoarseMesh_cover L image hWidth
  refine ⟨c, hCard.trans (Nat.mul_le_mul_left _ Finset.card_image_le), fun x hx ↦ hCover ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨home i, Finset.mem_image_of_mem home hi, fun j ↦ ?_⟩
  have hA := coordinateDist_meshCenter_le_of_mem_cell L (home i) (hHome i) j
  have hB := coordinateDist_meshCenter_le_of_mem_cell L i hxi j
  have h := dist_triangle (torusMeshCenter L (home i) j) (torusMeshCenter L i j) (x j)
  have hK : 0 ≤ K := by
    have hd : 0 < torusMeshWidth L m := div_pos L.property (Nat.cast_pos.mpr (NeZero.pos m))
    linarith only [hd, hWidth']
  linarith only [hA, hB, h, hWidth', hOther, hK]

set_option maxHeartbeats 1900000 in
/-- The same native auxiliary premise at one fixed sufficiently fine
width gives coarse upper bounds on every admissible healing mesh. -/
theorem exists_canonicalExchangeCoarseUpper_of_auxiliary
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ nominal Dcoarse u₀ : ℝ, 0 < nominal ∧ nominal < 1 ∧ 0 ≤ Dcoarse ∧ 0 < u₀ ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature) {K μ : ℝ},
      let u := v.scatteringLength
      u ≤ u₀ → u ≤ (nominal / 2) ^ 2 → u * R₀ ≤ nominal / 4 →
      β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 1 ≤ K → u * K ^ 3 = K →
      LocalTorusComparisonProfile (nativeCoarseAuxiliaryInteraction v) f u R₀ →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) v T) →
      CanonicalCoarseExchangeAuxiliary D nominal b v T K μ →
      CanonicalExchangeCoarseUpper Dcoarse b v T K μ := by
  obtain ⟨nominal, C, u₀, hl, hl₁, hC, hu₀, hCount⟩ :=
    exists_exchangeCoarseMesh_integral_localNumber_le_of_auxiliaryEnergy f hf hf₀ hM hSupp hPos hβ₀ hD
  refine ⟨nominal, 2752 * C, u₀, hl, hl₁, by positivity, hu₀, ?_⟩
  intro b v T K μ u hu' hSmall hRange hβ hK hScale hProfile hSupport hAux
  let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
  let β := T.val⁻¹ / rescaledKineticCoefficient
  obtain ⟨m, hm, hLo, hHi, hAux⟩ := hAux.exists_standardGrid hK
  let _ : NeZero m := ⟨hm.ne'⟩
  intro n hn hNLo hNHi j hj U s
  let _ : IsProbabilityMeasure U.exchangePositionMeasure :=
    instIsProbabilityMeasureConfigurationExchangePositionMeasure U
  let E := U.canonicalExchangeExcess T μ
  have hE : 0 ≤ E := U.canonicalExchangeExcess_nonneg T (hSupport j)
  have hU := v.scatteringLength_pos
  obtain ⟨c, hCard, hCover⟩ := exists_exchangeCoarseMesh_cover_otherGrid b.side hLo hHi hNHi s
  have hMono := exchange_integral_localNumber_mono
    (measurableSet_exchangeCoarseMeshRegion b.side s) (measurableSet_exchangeCoarseMeshRegion b.side c) hCover
    (integrable_const (μ := U.exchangePositionMeasure) (1 : ℝ)) (Eventually.of_forall fun _ ↦ zero_le_one)
  simp only [mul_one] at hMono
  have hCoarse := @hCount b.side H m _ (Fin (b.withParticles j).particles) _ U.exchangePositionMeasure
    (instIsProbabilityMeasureConfigurationExchangePositionMeasure U) (nativeCoarseAuxiliaryInteraction v)
    u K E β rfl hU hu' hSmall hRange hβ hK hLo hHi hScale hE hProfile
  have hCoarse' := hCoarse (fun hn s hs ↦ by
    have hh := hAux j hj U hn s hs
    simp only [ExchangeCoarseTranslatedAuxiliary, exchangeCoarseTranslatedRegion, sub_zero] at hh
    exact hh) c
  refine hMono.trans (hCoarse'.trans ?_)
  have hCard' : (c.card : ℝ) ≤ 344 * (s.card : ℝ) := by exact_mod_cast hCard
  have hWidth : torusMeshWidth b.side m ≤ 2 * torusMeshWidth b.side n :=
    hHi.trans (mul_le_mul_of_nonneg_left hNLo (by norm_num))
  have hm₀ := (zero_lt_one.trans_le hK).le.trans hLo
  have hPart := mul_le_mul hCard' (pow_le_pow_left₀ hm₀ hWidth 3) (pow_nonneg hm₀ _) (by positivity)
  have hEnergy : 0 ≤ E / u := div_nonneg hE hU.le
  have hScaled := mul_le_mul_of_nonneg_left (add_le_add hPart (le_rfl (a := E / u))) hC
  change C * ((c.card : ℝ) * torusMeshWidth b.side m ^ 3 + E / u) ≤
    2752 * C * ((s.card : ℝ) * torusMeshWidth b.side n ^ 3 + E / u)
  refine hScaled.trans ?_
  nlinarith only [mul_nonneg hC hEnergy]

end
end BoseEinstein
