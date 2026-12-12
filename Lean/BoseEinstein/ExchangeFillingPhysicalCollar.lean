import BoseEinstein.CanonicalExchangeCollarGeometry
import BoseEinstein.CanonicalExchangeOccupancyBootstrap
import BoseEinstein.CanonicalExchangeWeightedOccupancy
import BoseEinstein.CanonicalTerminalTotalCountLimit
import BoseEinstein.SparseFieldActiveTiltedGibbs

/-! Physical collar counts and their exact active tilted path readout. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped BigOperators Topology

open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- The projected translate of a grid cube is the local exchange chart cell,
even when its Cartesian location crosses a seam of the ambient torus. -/
theorem localTorusPositionProject_image_halfOpenCube (L : SideLength)
    (o : Fin 3 → ℝ) {K : ℝ} (hK : K ≤ L.val) :
    localTorusPositionProject L '' localHalfOpenCube o K =
      localExchangeCell L (localTorusPositionProject L o) K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y - o ∈ localHalfOpenCube 0 K := by
      intro j hj
      have h := hy j hj
      change 0 ≤ y j - o j ∧ y j - o j < 0 + K
      exact ⟨sub_nonneg.mpr h.1, by linarith only [h.2]⟩
    change localExchangeLift L (localTorusPositionProject L o) (localTorusPositionProject L y) ∈
      localHalfOpenCube 0 K
    have hProj : localExchangeProject L (localTorusPositionProject L o) (y - o) =
        localTorusPositionProject L y := by
      rw [localExchangeProject, ← localTorusPositionProject_add, sub_add_cancel]
    rw [← hProj, localExchangeLift_project L _ _ (localExchange_cube_subset hK hy')]
    exact hy'
  · intro hx
    let y := localExchangeLift L (localTorusPositionProject L o) x
    refine ⟨y + o, ?_, ?_⟩
    · intro j hj
      have h := hx j hj
      change 0 ≤ y j ∧ y j < 0 + K at h
      change o j ≤ y j + o j ∧ y j + o j < o j + K
      constructor <;> linarith only [h.1, h.2]
    · rw [localTorusPositionProject_add]
      exact localExchangeProject_lift L _ x

/-- The physical collar on the torus is the union of the collars in the
translated cell charts. -/
def exchangeFillingCollarRegion {I : Type*} (tori : Finset I) (L : SideLength)
    (corner : I → Torus L) (H a b : ℝ) : Set (Torus L) :=
  ⋃ i ∈ tori, localExchangeLift L (corner i) ⁻¹' canonicalExchangeCollar H a b

theorem measurableSet_exchangeFillingCollarRegion {I : Type*} (tori : Finset I)
    (L : SideLength) (corner : I → Torus L) (H a b : ℝ) :
    MeasurableSet (exchangeFillingCollarRegion tori L corner H a b) := by
  classical
  exact MeasurableSet.biUnion tori.countable_toSet fun i _ ↦
    (measurePreserving_localExchangeLift L (corner i)).measurable
      (isClosed_canonicalExchangeCollar H a b).measurableSet

/-- The physical healing-grid upper count therefore bounds the entire
collar by its surface volume plus one copy of the excess allowance. -/
theorem exchangeFilling_physicalCollarMean_le {I : Type*} {B : Box} {v : Interaction}
    (U : SectorSpectralTrial B v) (tori : Finset I)
    (base : Fin 3 → ℝ) (corner : I → Torus B.side)
    {H K a b D E u : ℝ} (hK : 0 < K) (hKH : K ≤ H) (hKL : K ≤ B.side.val)
    (ha : 0 ≤ a) (hb : b ≤ 5 * K) (hD : 0 ≤ D)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫ X, (localNumber (⋃ k ∈ G,
        localExchangeCell B.side (localTorusPositionProject B.side (localGridOrigin base K k)) K) X : ℝ)
        ∂U.exchangePositionMeasure) ≤ D * ((G.card : ℝ) * K ^ 3 + E / u)) :
    (∫ X, (localNumber (exchangeFillingCollarRegion tori B.side corner H a b) X : ℝ)
      ∂U.exchangePositionMeasure) ≤ 378 * D * ((tori.card : ℝ) * H ^ 2 * K) + D * (E / u) := by
  classical
  obtain ⟨G, hCard, hCover⟩ :=
    exists_canonicalExchangeCollarTorusGridCover tori B.side base corner hK hKH
  let Q := ⋃ k ∈ G, localExchangeCell B.side (localTorusPositionProject B.side (localGridOrigin base K k)) K
  have hQ : MeasurableSet Q := MeasurableSet.biUnion G.countable_toSet fun _ _ ↦
    measurableSet_localExchangeCell _ _ _
  have hSub : exchangeFillingCollarRegion tori B.side corner H a b ⊆ Q := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨k, hk, hxk⟩ := hCover i hi ha hb x hxi
    rw [localTorusPositionProject_image_halfOpenCube _ _ hKL] at hxk
    exact mem_iUnion₂.mpr ⟨k, hk, hxk⟩
  have hMono := exchange_integral_localNumber_mono
    (measurableSet_exchangeFillingCollarRegion tori B.side corner H a b) hQ hSub
    (integrable_const (μ := U.exchangePositionMeasure) (1 : ℝ))
    (Eventually.of_forall fun _ ↦ zero_le_one)
  simp only [mul_one] at hMono
  apply hMono.trans ((hCoarse G).trans ?_)
  have hVol := mul_le_mul_of_nonneg_right hCard (pow_nonneg hK.le 3)
  have hId : 378 * (tori.card : ℝ) * (H / K) ^ 2 * K ^ 3 =
      378 * ((tori.card : ℝ) * H ^ 2 * K) := by
    field_simp [hK.ne']
  rw [hId] at hVol
  calc
    _ ≤ D * (378 * ((tori.card : ℝ) * H ^ 2 * K) + E / u) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hVol _) hD
    _ = _ := by ring

/-- A cut test identity for a physical spectral trial gives the actual
phase-zero terminal count in every measurable region. -/
theorem SectorSpectralTrial.integral_exchangePositionMeasure_eq_tiltedTerminalCount
    {B : Box} {v : Interaction} (U : SectorSpectralTrial B v)
    (T : Temperature) {f : Torus B.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction B v T) (s : ℝ)
    (hTests : ∀ {G : Configuration B → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
      ∀ {M : ℝ}, (∀ X, G X ≤ M) →
        (∀ (σ : Equiv.Perm (Fin B.particles)) X, G (relabelConfiguration B σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding B v (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw B v T f s))
    {Q : Set (Torus B.side)} (hQ : MeasurableSet Q) :
    (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) =
      ∫ p, canonicalTerminalCount B Q (fun _ ↦ univ) p ∂canonicalStaticFieldTiltedLaw B v T f s := by
  let ν := canonicalStaticFieldTiltedLaw B v T f s
  let G (X : Configuration B) := (localNumber Q X : ℝ)
  have hG : Measurable G := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hQ)
  have hG₀ (X : Configuration B) : 0 ≤ G X := Nat.cast_nonneg _
  have hG₁ (X : Configuration B) : G X ≤ B.particles := by
    change (localNumber Q X : ℝ) ≤ (B.particles : ℝ)
    exact_mod_cast (show localNumber Q X ≤ B.particles from by
      simpa only [Fintype.card_fin] using localNumber_le_card Q X)
  have hSym σ X : G (relabelConfiguration B σ X) = G X := by
    exact congrArg (fun k : ℕ ↦ (k : ℝ)) (localNumber_relabelConfiguration B Q σ X)
  rw [U.integral_exchangePositionMeasure hG (fun X ↦ (Real.norm_of_nonneg (hG₀ X)).trans_le (hG₁ X)),
    (hTests hG hG₀ hG₁ hSym).tsum_eq]
  let P (p : CanonicalLoopSample B) := canonicalLoopHalfPath B T false p 1
  have hP : Measurable P :=
    (continuous_eval_const 1).measurable.comp (measurable_canonicalLoopHalfPath B T false)
  have hMid : Measurable (fun p : CanonicalLoopSample B ↦ p.2.1.1) := measurable_snd.fst.fst
  have hLaw : ν.map P = ν.map (fun p ↦ p.2.1.1) :=
    map_canonicalStaticFieldTiltedLaw_phase_eq_cut B v T hf hC hZ s false 1
  have hPh : (∫ p, G p.2.1.1 ∂ν) = ∫ p, G (P p) ∂ν := by
    rw [← integral_map hMid.aemeasurable hG.aestronglyMeasurable,
      ← integral_map hP.aemeasurable hG.aestronglyMeasurable, hLaw]
  change (∫ p, G p.2.1.1 ∂ν) = _
  rw [hPh]
  have hEnd : ∀ᵐ p ∂ν, pathEndpoints B (canonicalLoopHalfPath B T false p) = (p.2.1.1, p.2.1.2) := by
    have h := canonicalLoopHalfPath_endpoints_ae B v T false
    simp only [Bool.false_eq_true, ite_false] at h
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  apply integral_congr_ae
  filter_upwards [hEnd] with p hp
  rw [canonicalTerminalTotalCount_eq_localNumber]
  exact congrArg G (congrArg Prod.snd hp)

/-- The active physical state realizes every terminal mean while its
centered excess remains below the actual doubled attractive pressure. -/
theorem exists_activeAttractiveFieldExchangeTerminalCountLaw (b : Box)
    (a : SideLength) (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt f x) (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ}
    (hfC : ∀ x, f x ≤ C) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hActive : staticFieldMaxSectorRatio b (.hardSphere a) T f 1 μ =
      staticFieldSectorRatio b (.hardSphere a) T f 1 μ j)
    (hSupport : canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) :
    let v := Interaction.hardSphere a
    let B := b.withParticles j
    let η := canonicalStaticFieldTiltedLaw B v T f 1
    ∃ U : SectorSpectralTrial B v,
      U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (T.val * Real.log (staticFieldMaxSectorRatio b v T (fun x ↦ 2 * f x) 1 μ)) ∧
      ∀ {Q : Set (Torus B.side)}, MeasurableSet Q →
        (∫ X, (localNumber Q X : ℝ) ∂U.exchangePositionMeasure) =
          ∫ p, canonicalTerminalCount B Q (fun _ ↦ univ) p ∂η := by
  intro v B η
  obtain ⟨U, hE, hPressure, hLaw⟩ :=
    exists_activeAttractiveFieldGibbsTrial_of_doubledPressure b a T hf hCont hf₀ hfC μ j
      hZ hActive hSupport
  have hAbs (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T
    (f := f) 1 μ j (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hAbs 1 μ hZ)
  exact ⟨U, ⟨hE.1, hE.2.trans (sub_le_self _ (by positivity))⟩,
    fun hQ ↦ U.integral_exchangePositionMeasure_eq_tiltedTerminalCount T hf hAbs hZj 1 hLaw hQ⟩

end
end BoseEinstein
