import BoseEinstein.ExchangeCoarseVacuumCutDensity
import BoseEinstein.ExchangeCoarseTiltedDensity
import BoseEinstein.SparseFieldBoundedActiveGibbs

/-! Coarse weighted cut density of the actual bounded static field. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 2300000 in
/-- A physical auxiliary energy budget gives the coarse cut-density bound
in every tilted bounded-repulsion sector. This applies to either sign
of the external field, with the exact tilted free-energy excess. -/
theorem exists_staticFieldCutOneBodyDensity_bounded_coarse_le_of_auxiliaryDefect
    (profile : ℝ → ℝ) (hMeas : Measurable profile) (hNonneg : ∀ r, 0 ≤ profile r)
    {M R₀ : ℝ} (hBound : ∀ r, ‖profile r‖ ≤ M) (hSupp : ∀ r, R₀ < r → profile r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, profile (positionDisplacementNorm x))
    {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ l₀ D' u₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D' ∧ 0 < u₀ ∧
    ∀ (b : Box) (a : BoundedRepulsion) (H : SideLength) (T : Temperature)
      {f : Torus b.side → ℝ}, Measurable f →
      (∀ᵐ x ∂volume, ContinuousAt f x) → (∀ x, 0 ≤ f x) → ∀ {C : ℝ}, (∀ x, f x ≤ C) →
      ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ μ : ℝ,
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.bounded a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.bounded a) T) →
      ∀ {m : ℕ} [NeZero m] {u K β : ℝ}, H.val = 24 * K → 0 < u → u ≤ u₀ →
      u ≤ (l₀ / 2) ^ 2 → u * R₀ ≤ l₀ / 4 → β₀ ≤ β →
      1 ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K → u * K ^ 3 = K →
      LocalTorusComparisonProfile (.bounded a) profile u R₀ →
      let d := torusMeshWidth b.side m
      let n := exchangeCoarseMeshSubdivision b.side m l₀
      let l := torusMeshWidth b.side (m * n)
      let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
      let q := staticFieldSectorWeight b (.bounded a) T f c μ
      let E := staticFieldSectorExcess b (.bounded a) T f c μ
      (∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.bounded a)),
        0 < j.val →
        E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded a) T +
          μ * ((b.particles : ℝ) - j.val) →
        ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
          ∃ auxiliary : Child m → FockSpectralTrial H (.bounded a),
            (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) ∧
            (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
              ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
                ∑ j ∈ cells, (auxiliary j).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
            (∑ j' ∈ cells, ((auxiliary j').localGridPairEnergyMean base l (localSubdivisionFinset n) +
              (auxiliary j').massiveReferenceDefect β u)) ≤
              D * (E j + (cells.card : ℝ) * K + u * ∫ X,
                (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂U.exchangePositionMeasure)) →
      ∀ (j : Fin (b.particles + 1)) (cells : Finset (Child m)),
        (∑ c' ∈ cells, ∫⁻ x in torusMeshCell b.side c', ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded a) T f c x) ≤
          (cells.card : ℝ≥0∞) * ENNReal.ofReal (D' * d ^ 3) + ENNReal.ofReal (D' * (q j * E j / u)) := by
  obtain ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, hCoarse⟩ :=
    exists_exchangeCoarseMesh_integral_localNumber_le_of_auxiliaryEnergy profile
      hMeas hNonneg hBound hSupp hPos hβ₀ hD
  refine ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, ?_⟩
  intro b a H T f hf hCont hf₀ C hfC c hc μ hSupport m _ u K β hH hu hu' hul hRad hβ hK hWidth hWidth' hScale
    hProfile d n l base q E hAux j cells
  let v := Interaction.bounded a
  let B := b.withParticles j
  have hZ := boundedPartitionFunction_pos b a T
  have hZj := boundedPartitionFunction_pos B a T
  by_cases hj : 0 < j.val
  swap
  · have hZero := canonicalStaticFieldCutOneBodyDensity_eq_zero_of_particles_eq_zero
        (b := b.withParticles j) (Nat.eq_zero_of_not_pos hj) (.bounded a) T f c
    simp only [hZero, Pi.zero_apply, mul_zero, lintegral_zero, Finset.sum_const_zero, zero_le]
  have hfAbs (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hTrial : ∃ U : SectorSpectralTrial B v,
      E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b v T +
        μ * ((b.particles : ℝ) - j.val) ∧
      ∀ {G : Configuration B → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin B.particles)) X, G (relabelConfiguration B σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding B v (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw B v T f c) := by
    rcases hc with h | h
    · subst c
      exact exists_staticFieldSectorBoundedAttractiveGibbsTrial b a T hf hCont hf₀ hfC μ j hZj
    · subst c
      exact exists_staticFieldSectorBoundedRepulsiveGibbsTrial b a T hf hCont hf₀ hfAbs zero_le_one μ j hZj
  obtain ⟨U, hU, hTests⟩ := hTrial
  have hq := staticFieldSectorWeight_pos_le_one b v T hf hfAbs c μ j hZ hZj
  have hE : 0 ≤ E j := staticFieldSectorExcess_nonneg b v T hf hfAbs c μ j hZj (hSupport j)
  have hCount := @hCoarse b.side H m _ (Fin B.particles) _ U.exchangePositionMeasure
    (instIsProbabilityMeasureConfigurationExchangePositionMeasure U) v u K (E j) β hH hu hu' hul
    hRad hβ hK hWidth hWidth' hScale hE hProfile (hAux j U hj hU) cells
  exact staticFieldCutOneBodyDensity_weighted_mesh_le B v T f c cells hq.1.le hq.2 hD' hE hu
    (U.lintegral_canonicalStaticFieldCutOneBodyDensity_eq_count T hf hfAbs hZj c hTests
      (measurableSet_exchangeCoarseMeshRegion b.side cells)) hCount

end
end BoseEinstein
