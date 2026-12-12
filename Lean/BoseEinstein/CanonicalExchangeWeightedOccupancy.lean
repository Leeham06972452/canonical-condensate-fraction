import BoseEinstein.CanonicalTerminalTotalCountLimit
import BoseEinstein.CondensateProofScalesFine
import BoseEinstein.LocalNumberTailFock
import BoseEinstein.LocalParticleExchangeEstimates
import BoseEinstein.LocalTorusSpectralBound
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.LiminfLimsup

/-!
# Weighted multiple occupancy and local number tails

The coarse exchange bound controls the enlarged-region term in the fine-cell
inequality. A partition of every unit cell then controls its upper number tail
by the fine-cell multiple count, including in the phase-zero canonical law.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {X ι C : Type*} [MeasurableSpace X] [Fintype ι] [Fintype C]

/-- The sum of the expected counts of particles in multiply occupied fine cells. -/
def exchangeMultipleOccupancyMean (μ : Measure (ι → X)) {k : C → ℕ}
    (fine : (c : C) → Fin (k c) → Set X) : ℝ :=
  ∑ c, ∑ d, ∫ z, (localMultipleCount (fine c d) z : ℝ) ∂μ

/-- The sum of the expected upper-tail counts of the unit cells. -/
def exchangeNumberTailMean (μ : Measure (ι → X)) (cell : C → Set X) (M : ℕ) : ℝ :=
  ∑ c, ∫ z, numberTail M (localNumber (cell c) z) ∂μ

theorem exchangeNumberTailMean_nonneg (μ : Measure (ι → X)) (cell : C → Set X)
    (M : ℕ) : 0 ≤ exchangeNumberTailMean μ cell M :=
  Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ numberTail_nonneg _ _))

/-- A refinement of each unit cell bounds the summed tail expectation under
any finite position law in the given sector. -/
theorem exchangeNumberTailMean_le_two_multiple (μ : Measure (ι → X)) [IsFiniteMeasure μ]
    (cell : C → Set X) {k : C → ℕ} (fine : (c : C) → Fin (k c) → Set X)
    (hMeas : ∀ c d, MeasurableSet (fine c d))
    (hDisj : ∀ c, Pairwise (fun d e ↦ Disjoint (fine c d) (fine c e)))
    (hCover : ∀ c, (⋃ d, fine c d) = cell c)
    {M : ℕ} (hM : ∀ c, 2 * k c ≤ M) :
    exchangeNumberTailMean μ cell M ≤ 2 * exchangeMultipleOccupancyMean μ fine := by
  rw [exchangeNumberTailMean, exchangeMultipleOccupancyMean, Finset.mul_sum]
  refine Finset.sum_le_sum (fun c _ ↦ ?_)
  have h := integral_numberTail_localNumber_le_two_mul_sum_multiple (fine c) (hMeas c)
    (hDisj c) (μ := μ) (w := fun _ ↦ 1) (integrable_const 1)
    (Eventually.of_forall (fun _ ↦ zero_le_one)) (M := M) (by simpa using hM c)
  simpa only [hCover c, mul_one] using h

/-- The fine-cell bound can use the actual enlarged-region count in the same
position law. The scales are `H = h K` and `V = h K³`. -/
theorem exchange_weighted_multiple_occupancy (μ : Measure (ι → X)) (enlarged : Set X)
    {k : C → ℕ} (fine : (c : C) → Fin (k c) → Set X)
    {q u H V l E A D B : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hu : 0 < u)
    (hH : 0 < H) (hV : 0 < V) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hscale : u * V = H) (hE : q * E ≤ B * H)
    (hcoarse : u * (∫ z, (localNumber enlarged z : ℝ) ∂μ) ≤ D * (H + E))
    (hexchange : (u / l ^ 3) * exchangeMultipleOccupancyMean μ fine ≤
      A * (E + H / l + u * (∫ z, (localNumber enlarged z : ℝ) ∂μ))) :
    q / V * exchangeMultipleOccupancyMean μ fine ≤ A * ((1 + D) * B + 1 + D) * l ^ 2 :=
  exchange_multiple_occupancy_scaled hq hq₁ hu hH hV hl hl₁ hA hD hB hscale hE hcoarse hexchange

/-- A bounded subcell count gives a cutoff uniform in all states and unit
cells with the same mesh size and geometric constant. -/
private theorem exists_exchange_tail_cutoff {J : Type*} {C : J → Type*}
    (k : (j : J) → C j → ℕ) {l G : ℝ}
    (hcap : ∀ j c, (k j c : ℝ) ≤ G / l ^ 3) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ j c, 2 * k j c ≤ M := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * (G / l ^ 3))
  refine ⟨M₀, fun M hM j c ↦ ?_⟩
  have h := (mul_le_mul_of_nonneg_left (hcap j c) (by norm_num : (0 : ℝ) ≤ 2)).trans hM₀
  exact (by exact_mod_cast h : 2 * k j c ≤ M₀).trans hM

/-- Bounds by a constant times the square of each fixed sufficiently small
mesh imply the iterated upper-limit assertion for weighted number tails. -/
private theorem tendsto_limsup_exchange_tails {J : Type*} {f : Filter J} [NeBot f]
    (tail : ℕ → J → ℝ) {l₀ A : ℝ} (hl₀ : 0 < l₀) (hA : 0 ≤ A)
    (hNonneg : ∀ M, ∀ᶠ j in f, 0 ≤ tail M j)
    (hBound : ∀ l, 0 < l → l < l₀ → l ≤ 1 →
      ∃ M₀ : ℕ, ∀ᶠ j in f, ∀ M ≥ M₀, tail M j ≤ A * l ^ 2) :
    Tendsto (fun M : ℕ ↦ limsup (tail M) f) atTop (𝓝 0) := by
  have hLimsup (M : ℕ) {a : ℝ} (h : ∀ᶠ j in f, tail M j ≤ a) :
      0 ≤ limsup (tail M) f ∧ limsup (tail M) f ≤ a := by
    refine ⟨le_limsup_of_le ⟨a, h⟩ (fun b hb ↦ ?_), ?_⟩
    · obtain ⟨j, hj, hj'⟩ := ((hNonneg M).and hb).exists
      exact hj.trans hj'
    · exact limsup_le_of_le (Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, hNonneg M⟩) h
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨M₀, hM₀⟩ := hBound (min (l₀ / 2) (1 / 2))
      (lt_min (by linarith) (by norm_num))
      ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_right _ _).trans (by norm_num))
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact ha.trans_le (hLimsup M (hM₀.mono (fun _ hj ↦ hj M hM))).1
  · intro ε hε
    let l := min (min (l₀ / 2) (1 / 2)) (ε / (2 * (A + 1)))
    have hA' : 0 < A + 1 := by linarith
    have hl : 0 < l := lt_min (lt_min (by linarith) (by norm_num)) (div_pos hε (by positivity))
    have hl₀' : l < l₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hl₁ : l ≤ 1 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
    have hsmall : A * l ^ 2 < ε := by
      have h₁ : l ^ 2 ≤ l := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left hl₁ hl.le
      have h₂ : (A + 1) * l ≤ ε / 2 := by
        calc
          _ ≤ (A + 1) * (ε / (2 * (A + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hA'.le
          _ = _ := by field_simp [hA'.ne']
      linarith [mul_le_mul_of_nonneg_left h₁ hA]
    obtain ⟨M₀, hM₀⟩ := hBound l hl hl₀' hl₁
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact (hLimsup M (hM₀.mono (fun _ hj ↦ hj M hM))).2.trans_lt hsmall

/-- The weighted multiple-count and iterated number-tail bounds for a family
of finite position laws. The fine partition and all exchange bounds may
depend on the state, with a single capacity bound at each fixed mesh size. -/
theorem exchange_weighted_occupancy_and_uniform_integrability
    {J : Type*} {f : Filter J} [NeBot f] {X ι C : J → Type*}
    [∀ j, MeasurableSpace (X j)] [∀ j, Fintype (ι j)] [∀ j, Fintype (C j)]
    (μ : (j : J) → Measure (ι j → X j)) [∀ j, IsFiniteMeasure (μ j)]
    (cell : (j : J) → C j → Set (X j)) (enlarged : (j : J) → Set (X j))
    (k : ℝ → (j : J) → C j → ℕ)
    (fine : (l : ℝ) → (j : J) → (c : C j) → Fin (k l j c) → Set (X j))
    (q u H V E : J → ℝ) {l₀ A D B G : ℝ}
    (hl₀ : 0 < l₀) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hScale : ∀ᶠ j in f, 0 ≤ q j ∧ q j ≤ 1 ∧ 0 < u j ∧ 0 < H j ∧
      0 < V j ∧ u j * V j = H j ∧ q j * E j ≤ B * H j)
    (hCoarse : ∀ᶠ j in f,
      u j * (∫ z, (localNumber (enlarged j) z : ℝ) ∂μ j) ≤ D * (H j + E j))
    (hMeas : ∀ l j c d, MeasurableSet (fine l j c d))
    (hDisj : ∀ l j c, Pairwise (fun d e ↦ Disjoint (fine l j c d) (fine l j c e)))
    (hCover : ∀ l j c, (⋃ d, fine l j c d) = cell j c)
    (hCap : ∀ l, 0 < l → l < l₀ → l ≤ 1 → ∀ j c, (k l j c : ℝ) ≤ G / l ^ 3)
    (hExchange : ∀ l, 0 < l → l < l₀ → l ≤ 1 → ∀ᶠ j in f,
      (u j / l ^ 3) * exchangeMultipleOccupancyMean (μ j) (fine l j) ≤
        A * (E j + H j / l + u j * (∫ z, (localNumber (enlarged j) z : ℝ) ∂μ j))) :
    (∀ l, 0 < l → l < l₀ → l ≤ 1 →
      limsup (fun j ↦ q j / V j * exchangeMultipleOccupancyMean (μ j) (fine l j)) f ≤
        A * ((1 + D) * B + 1 + D) * l ^ 2) ∧
    Tendsto (fun M : ℕ ↦ limsup (fun j ↦ q j / V j * exchangeNumberTailMean (μ j) (cell j) M) f)
      atTop (𝓝 0) := by
  let L := A * ((1 + D) * B + 1 + D)
  have hFine (l : ℝ) (hl : 0 < l) (hl₀' : l < l₀) (hl₁ : l ≤ 1) :
      ∀ᶠ j in f, q j / V j * exchangeMultipleOccupancyMean (μ j) (fine l j) ≤ L * l ^ 2 := by
    filter_upwards [hScale, hCoarse, hExchange l hl hl₀' hl₁] with j hs hc he
    obtain ⟨hq, hq₁, hu, hH, hV, hUV, hE⟩ := hs
    exact exchange_weighted_multiple_occupancy (μ j) (enlarged j) (fine l j)
      hq hq₁ hu hH hV hl hl₁ hA hD hB hUV hE hc he
  constructor
  · intro l hl hl₀' hl₁
    have hNonneg : ∀ᶠ j in f, 0 ≤ q j / V j * exchangeMultipleOccupancyMean (μ j) (fine l j) := by
      filter_upwards [hScale] with j hs
      exact mul_nonneg (div_nonneg hs.1 hs.2.2.2.2.1.le)
        (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦
          integral_nonneg (fun _ ↦ Nat.cast_nonneg _))))
    exact limsup_le_of_le (Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, hNonneg⟩)
      (hFine l hl hl₀' hl₁)
  · have hL : 0 ≤ L := by dsimp only [L]; positivity
    apply tendsto_limsup_exchange_tails _ (A := 2 * L) hl₀ (by positivity)
    · intro M
      filter_upwards [hScale] with j hs
      exact mul_nonneg (div_nonneg hs.1 hs.2.2.2.2.1.le)
        (exchangeNumberTailMean_nonneg (μ j) (cell j) M)
    · intro l hl hl₀' hl₁
      obtain ⟨M₀, hM₀⟩ := exists_exchange_tail_cutoff (k l) (hCap l hl hl₀' hl₁)
      refine ⟨M₀, ?_⟩
      filter_upwards [hScale, hFine l hl hl₀' hl₁] with j hs hf
      intro M hM
      have h := exchangeNumberTailMean_le_two_multiple (μ j) (cell j) (fine l j)
        (hMeas l j) (hDisj l j) (hCover l j) (hM₀ M hM j)
      have hw := mul_le_mul_of_nonneg_left h (div_nonneg hs.1 hs.2.2.2.2.1.le)
      linarith only [hw, hf]

/-- At the phase-zero cut, the path-law expectation of any measurable count
test equals its expectation in the physical position law. -/
theorem integral_canonicalPhaseZero_number_test (b : Box) (v : Interaction) (T : Temperature)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (test : ℕ → ℝ) :
    (∫ p, test (localNumber Q (canonicalPhaseZeroConfiguration b p)) ∂canonicalLoopMeasure b v T) =
      ∫ z, test (localNumber Q z) ∂canonicalHalfPositionMeasure b v T := by
  rw [← map_canonicalLoopMeasure_phaseZeroConfiguration b v T]
  exact (integral_map (measurable_canonicalPhaseZeroConfiguration b).aemeasurable
    (((measurable_of_countable test).comp (measurable_localNumber hQ)).aestronglyMeasurable)).symm

private def exchangeUnitFineIndex (p : ℕ) : Fin (p ^ 3) ≃ (Fin 3 → Fin p) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The fine cubes of a torus position chart in a unit-scale subdivision. -/
def exchangeUnitFineCell (L : SideLength) (a : Fin 3 → ℝ) (d : ℝ) (p : ℕ)
    (j : Fin (p ^ 3)) : Set (Torus L) :=
  localTorusPositionLift L ⁻¹'
    localHalfOpenCube (localGridOrigin a d (localSubdivisionIndex p (exchangeUnitFineIndex p j))) d

/-- Every chart cube of side in `[1,2]` has a measurable disjoint subdivision
with fine side in `[l,2l]` and at most `8/l³` fine cells. -/
theorem exists_exchange_unit_subdivision (L : SideLength) (a : Fin 3 → ℝ) {s l : ℝ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ 2) (hl : 0 < l) (hl₂ : l ≤ 1 / 2) :
    ∃ (p : ℕ) (d : ℝ), d ∈ Icc l (2 * l) ∧ ((p ^ 3 : ℕ) : ℝ) ≤ 8 / l ^ 3 ∧
      (∀ j, MeasurableSet (exchangeUnitFineCell L a d p j)) ∧
      Pairwise (fun j j' ↦ Disjoint (exchangeUnitFineCell L a d p j) (exchangeUnitFineCell L a d p j')) ∧
      (⋃ j, exchangeUnitFineCell L a d p j) = localTorusPositionLift L ⁻¹' localHalfOpenCube a s := by
  obtain ⟨p, _, d, hd, hs⟩ := exists_condensate_terminal_subdivision
    (a := 2 * l) (L := s) (by positivity) (by linarith)
  have hd' : d ∈ Icc l (2 * l) := by
    exact ⟨by linarith only [hd.1], hd.2⟩
  have hp : (p : ℝ) ≤ 2 / l := by
    apply (le_div_iff₀ hl).2
    exact (mul_le_mul_of_nonneg_left hd'.1 (Nat.cast_nonneg p)).trans (hs.symm.le.trans hs₂)
  have hcap : ((p ^ 3 : ℕ) : ℝ) ≤ 8 / l ^ 3 := by
    simpa only [Nat.cast_pow, div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_left₀ (Nat.cast_nonneg p) hp 3
  have hd₀ := hl.trans_le hd'.1
  refine ⟨p, d, hd', hcap, fun _ ↦ (measurePreserving_localTorusPositionLift L).measurable
    (measurableSet_localHalfOpenCube _ _), ?_, ?_⟩
  · intro j j' hj
    exact Set.disjoint_left.2 (fun _ hx hy ↦ Set.disjoint_left.1
      (pairwise_disjoint_localHalfOpenCube_subdivision a hd₀ p
        ((exchangeUnitFineIndex p).injective.ne hj)) hx hy)
  · let e := exchangeUnitFineIndex p
    let Q (j : Fin 3 → Fin p) := localHalfOpenCube (localGridOrigin a d (localSubdivisionIndex p j)) d
    change (⋃ j, localTorusPositionLift L ⁻¹' Q (e j)) = _
    rw [e.surjective.iUnion_comp (fun j ↦ localTorusPositionLift L ⁻¹' Q j), ← preimage_iUnion]
    dsimp only [Q]
    rw [iUnion_localHalfOpenCube_subdivision a hd₀ p, mul_comm d (p : ℝ), ← hs]

section Sector

/-- The diagonal position law of the density matrix in the input particle sector. -/
def SectorSpectralTrial.exchangePositionMeasure {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) : Measure (Configuration b) :=
  spectralSpatialMeasure s.weight (fun i ↦ (formEmbedding b v (s.state i)).val)

instance {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) :
    IsProbabilityMeasure s.exchangePositionMeasure := by
  constructor
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  have hNorm (i : s.Index) : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
  have hWeight : Summable (fun i ↦ s.weight i * ‖ψ i‖ ^ 2) := by
    simpa only [hNorm, one_pow, mul_one] using s.weight_sum.summable
  change spectralSpatialMeasure s.weight ψ univ = 1
  rw [spectralSpatialMeasure_apply s.weight ψ s.weight_nonneg hWeight MeasurableSet.univ]
  simp only [Measure.restrict_univ, integral_lp_norm_sq, hNorm, one_pow, mul_one, s.weight_sum.tsum_eq,
    ENNReal.ofReal_one]

/-- Bounded measurable observables of the input position law agree with the
weighted sector traces used in the kinetic and interaction estimates. -/
theorem SectorSpectralTrial.integral_exchangePositionMeasure {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {g : Configuration b → ℝ} (hg : Measurable g)
    {A : ℝ} (hBound : ∀ z, ‖g z‖ ≤ A) :
    (∫ z, g z ∂s.exchangePositionMeasure) =
      ∑' i, s.weight i * ∫ z, g z * ‖(formEmbedding b v (s.state i)).val z‖ ^ 2 := by
  let μ : Measure (Configuration b) := volume
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  let w (i : s.Index) (z : Configuration b) := s.weight i * ‖ψ i z‖ ^ 2
  have hInt : Integrable g s.exchangePositionMeasure :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hg.aestronglyMeasurable A (Eventually.of_forall hBound))
  change (∫ z, g z ∂Measure.sum (fun i ↦ μ.withDensity (fun z ↦ ENNReal.ofReal (w i z)))) = _
  change Integrable g (Measure.sum (fun i ↦ μ.withDensity (fun z ↦ ENNReal.ofReal (w i z)))) at hInt
  rw [integral_sum_measure hInt]
  refine tsum_congr (fun i ↦ ?_)
  have hMeas : Measurable (fun z ↦ ENNReal.ofReal (w i z)) :=
    ((Lp.stronglyMeasurable (ψ i)).measurable.norm.pow_const 2 |>.const_mul _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hMeas
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg (s.weight_nonneg i) (sq_nonneg _)), smul_eq_mul]
  dsimp only [w, ψ]
  ring

theorem SectorSpectralTrial.integral_exchangePositionMeasure_numberTail {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (M : ℕ) :
    (∫ z, numberTail M (localNumber Q z) ∂s.exchangePositionMeasure) = s.localNumberTailMean Q M := by
  apply s.integral_exchangePositionMeasure ((measurable_numberTail M).comp (measurable_localNumber hQ))
    (A := b.particles)
  intro z
  change ‖numberTail M (localNumber Q z)‖ ≤ (b.particles : ℝ)
  rw [Real.norm_of_nonneg (numberTail_nonneg _ _)]
  refine (numberTail_le_coe _ _).trans ?_
  exact_mod_cast (localNumber_le_card Q z).trans_eq (Fintype.card_fin b.particles)

theorem SectorSpectralTrial.integral_exchangePositionMeasure_gridMultiple {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (a : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) :
    (∑ j ∈ I, ∫ z, (localMultipleCount
      (localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin a l j) l) z : ℝ)
      ∂s.exchangePositionMeasure) = s.localGridMultipleCountMean a l I := by
  classical
  let Q (j : Fin 3 → ℤ) :=
    localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin a l j) l
  let F (j : Fin 3 → ℤ) (i : s.Index) := s.weight i * ∫ z,
    (localMultipleCount (Q j) z : ℝ) * ‖(formEmbedding b v (s.state i)).val z‖ ^ 2
  have hS (j : Fin 3 → ℤ) : Summable (F j) := by
    simpa only [F, Q, localTorusGridMultipleCountMean, Finset.sum_singleton] using
      (s.localGridMultipleCountMean_hasSum a l {j}).1.summable
  calc
    _ = ∑ j ∈ I, ∑' i, F j i := by
      apply Finset.sum_congr rfl
      intro j _
      have hQ : MeasurableSet (Q j) := (measurePreserving_localTorusPositionLift b.side).measurable
        (measurableSet_localHalfOpenCube _ _)
      apply s.integral_exchangePositionMeasure (measurable_localMultipleCount_real hQ) (A := b.particles)
      intro z
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast ((localMultipleCount_le_localNumber (Q j) z).trans
        (localNumber_le_card (Q j) z)).trans_eq (Fintype.card_fin b.particles)
    _ = ∑' i, ∑ j ∈ I, F j i := (Summable.tsum_finsetSum (fun j _ ↦ hS j)).symm
    _ = _ := by
      simp only [SectorSpectralTrial.localGridMultipleCountMean, localTorusGridMultipleCountMean,
        F, Q, Finset.mul_sum]

end Sector

end
end BoseEinstein
