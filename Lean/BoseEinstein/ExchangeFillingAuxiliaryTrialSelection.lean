import BoseEinstein.ExchangeFillingAuxiliaryTrial
import BoseEinstein.FockSpectralCutoff

/-! A single family of auxiliary trials with vanishing errors in ordered limits. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- On an eventual set of boxes, one can choose stationary auxiliary trials
whose density and upper free-energy errors both vanish along the full filter. -/
theorem exists_exchangeFilling_auxiliaryTrial_selection
    {ι : Type*} (l : Filter ι) (v : ι → Interaction) (H : ι → SideLength) (β : ι → ℝ)
    (hβpos : ∀ i, 0 < β i) {βstar : ℝ} (hβstar : 0 < βstar)
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    {R₀ : ℝ} (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ R₀ * (v i).scatteringLength)
    (hTemp : ∀ᶠ i in l, βstar ≤ β i ∧ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hHeal : ∀ᶠ i in l, (v i).scatteringLength ^ (-(1 / 2 : ℝ)) ≤ (H i).val) :
    ∃ S : Set ι, S ∈ l ∧
      ∃ s : ∀ i : S, FockSpectralTrial (H i.val) (v i.val),
      ∃ e : S → ℝ,
        Tendsto e (comap (Subtype.val : S → ι) l) (𝓝 0) ∧
        Tendsto (fun i : S ↦ (s i).meanParticles / (H i.val).val ^ 3)
          (comap (Subtype.val : S → ι) l) (𝓝 1) ∧
        ∀ i : S, (s i).translationInvariantSpatialMeans ∧ Summable (s i).weightedSectorEnergy ∧
          (0 ≤ e i ∧ |(s i).meanParticles / (H i.val).val ^ 3 - 1| ≤ e i) ∧
          ((s i).rescaledFreeEnergy (hβpos i.val) / (H i.val).val ^ 3 + idealContinuumLogPressure (β i.val) / β i.val) /
            (v i.val).scatteringLength ≤
              localScatteringPolynomial (zetaThreeHalves * β i.val ^ (-(3 / 2 : ℝ))) 1 + e i := by
  let J (i : ι) := localScatteringPolynomial (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) 1
  let works (i : ι) (e : ℝ) (s : FockSpectralTrial (H i) (v i)) :=
    s.translationInvariantSpatialMeans ∧ Summable s.weightedSectorEnergy ∧
      (0 ≤ e ∧ |s.meanParticles / (H i).val ^ 3 - 1| ≤ e) ∧
      (s.rescaledFreeEnergy (hβpos i) / (H i).val ^ 3 + idealContinuumLogPressure (β i) / β i) /
        (v i).scatteringLength ≤ J i + e
  let P (i : ι) : Set ℝ := {e | ∃ s, works i e s}
  have hFeasible (r : ℝ) (hr : 0 < r) : ∀ᶠ i in l, r ∈ P i := by
    filter_upwards [eventually_exchangeFilling_auxiliaryTrial v β hβpos hβstar hr hr hu hRange hTemp, hHeal]
      with i hi hHi
    obtain ⟨s, hStat, hE, hMean, hFree⟩ := hi (H i) hHi
    exact ⟨s, hStat, hE, ⟨hr.le, hMean⟩, hFree⟩
  have hBelow (i : ι) : BddBelow (P i) :=
    ⟨0, fun e he ↦ (Exists.choose_spec he).2.2.1.1⟩
  let S := {i | (1 : ℝ) ∈ P i}
  have hS : S ∈ l := hFeasible 1 one_pos
  have hChoose (i : S) : ∃ e, e ∈ P i.val ∧ e < sInf (P i.val) + (v i.val).scatteringLength :=
    exists_lt_of_csInf_lt ⟨1, i.property⟩ (lt_add_of_pos_right _ (v i.val).scatteringLength_pos)
  choose e he hNear using hChoose
  choose s hs using he
  let L := comap (Subtype.val : S → ι) l
  have hU : Tendsto (fun i : S ↦ (v i.val).scatteringLength) L (𝓝 0) := hu.comp tendsto_comap
  have hNonneg (i : S) : 0 ≤ e i := (hs i).2.2.1.1
  have hE : Tendsto e L (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      exact Eventually.of_forall fun i ↦ hc.trans_le (hNonneg i)
    · intro c hc
      have hF : ∀ᶠ i : S in L, c / 2 ∈ P i.val :=
        tendsto_comap.eventually (hFeasible (c / 2) (half_pos hc))
      filter_upwards [hF, hU.eventually_lt_const (half_pos hc)] with i hi hui
      have hInf := csInf_le (hBelow i.val) hi
      linarith only [hNear i, hInf, hui]
  refine ⟨S, hS, s, e, hE, ?_, hs⟩
  apply Metric.tendsto_nhds.mpr
  intro c hc
  filter_upwards [hE.eventually_lt_const hc] with i hi
  rw [Real.dist_eq]
  exact (hs i).2.2.1.2.trans_lt hi

/-- Finite number cutoffs supply the square moment needed by the native
joint exchange while preserving the ordered density and energy bounds. -/
theorem exists_exchangeFilling_auxiliaryTrial_selection_withNumberSquare
    {ι : Type*} (l : Filter ι) (v : ι → Interaction) (H : ι → SideLength) (β : ι → ℝ)
    (hβpos : ∀ i, 0 < β i) {βstar : ℝ} (hβstar : 0 < βstar)
    (hu : Tendsto (fun i ↦ (v i).scatteringLength) l (𝓝 0))
    {R₀ : ℝ} (hRange : ∀ᶠ i in l, confinementRange (v i) ≤ R₀ * (v i).scatteringLength)
    (hTemp : ∀ᶠ i in l, βstar ≤ β i ∧ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hHeal : ∀ᶠ i in l, (v i).scatteringLength ^ (-(1 / 2 : ℝ)) ≤ (H i).val) :
    ∃ S : Set ι, S ∈ l ∧
      ∃ s : ∀ i : S, FockSpectralTrial (H i.val) (v i.val),
      ∃ e : S → ℝ,
        Tendsto e (comap (Subtype.val : S → ι) l) (𝓝 0) ∧
        Tendsto (fun i : S ↦ (s i).meanParticles / (H i.val).val ^ 3)
          (comap (Subtype.val : S → ι) l) (𝓝 1) ∧
        ∀ i : S, (s i).translationInvariantSpatialMeans ∧ Summable (s i).weightedSectorEnergy ∧
          (0 ≤ e i ∧ |(s i).meanParticles / (H i.val).val ^ 3 - 1| ≤ e i) ∧
          ((s i).rescaledFreeEnergy (hβpos i.val) / (H i.val).val ^ 3 + idealContinuumLogPressure (β i.val) / β i.val) /
            (v i.val).scatteringLength ≤
              localScatteringPolynomial (zetaThreeHalves * β i.val ^ (-(3 / 2 : ℝ))) 1 + e i ∧
          Summable (fun n ↦ (s i).numberWeight n * (n : ℝ) ^ 2) := by
  obtain ⟨S, hS, s, e, he, _, hs⟩ :=
    exists_exchangeFilling_auxiliaryTrial_selection l v H β hβpos hβstar hu hRange hTemp hHeal
  let u (i : S) := (v i.val).scatteringLength
  let V (i : S) := (H i.val).val ^ 3
  have hu₀ (i : S) : 0 < u i := (v i.val).scatteringLength_pos
  have hV (i : S) : 0 < V i := pow_pos (H i.val).property _
  have hCut (i : S) := (s i).exists_numberCutoff_rescaled (hβpos i.val) (hs i).1 (hs i).2.1
    (mul_pos (hu₀ i) (hV i)) (mul_pos (mul_pos (hu₀ i) (hu₀ i)) (hV i))
  choose t hStat hEnergy hSq hRawMean hRawFree using hCut
  let err (i : S) := e i + u i
  have hU : Tendsto u (comap (Subtype.val : S → ι) l) (𝓝 0) := hu.comp tendsto_comap
  have hErr : Tendsto err (comap (Subtype.val : S → ι) l) (𝓝 0) := by
    simpa only [err, zero_add] using he.add hU
  have hMean (i : S) : |(t i).meanParticles / V i - 1| ≤ err i := by
    have hDiff : |(t i).meanParticles / V i - (s i).meanParticles / V i| ≤ u i := by
      rw [← sub_div, abs_div, abs_of_pos (hV i)]
      exact (div_le_iff₀ (hV i)).mpr (hRawMean i).le
    calc
      _ = |((t i).meanParticles / V i - (s i).meanParticles / V i) +
          ((s i).meanParticles / V i - 1)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hDiff (hs i).2.2.1.2).trans_eq (add_comm _ _))
  refine ⟨S, hS, t, err, hErr, ?_, fun i ↦
    ⟨hStat i, hEnergy i, ⟨add_nonneg (hs i).2.2.1.1 (hu₀ i).le, hMean i⟩, ?_, hSq i⟩⟩
  · apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hErr.eventually_lt_const hr] with i hi
    rw [Real.dist_eq]
    exact (hMean i).trans_lt hi
  · let P := idealContinuumLogPressure (β i.val) / β i.val
    let free (q : FockSpectralTrial (H i.val) (v i.val)) := q.rescaledFreeEnergy (hβpos i.val)
    have hDiff : (free (t i) - free (s i)) / V i / u i ≤ u i := by
      calc
        _ ≤ (u i * u i * V i) / V i / u i :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right ((le_abs_self _).trans (hRawFree i).le) (hV i).le) (hu₀ i).le
        _ = u i := by field_simp [(hV i).ne', (hu₀ i).ne']
    have hFree := (hs i).2.2.2
    change (free (s i) / V i + P) / u i ≤ _ at hFree
    change (free (t i) / V i + P) / u i ≤ _
    calc
      _ = (free (s i) / V i + P) / u i + (free (t i) - free (s i)) / V i / u i := by ring
      _ ≤ _ := by simpa only [err, add_assoc] using add_le_add hFree hDiff

/-- A single family of hard-sphere trials with vanishing errors. -/
theorem exists_exchangeFilling_auxiliaryHardSphereTrial_selection
    {ι : Type*} (l : Filter ι) (a H : ι → SideLength) (β : ι → ℝ)
    (hβpos : ∀ i, 0 < β i) {βstar : ℝ} (hβstar : 0 < βstar)
    (hu : Tendsto (fun i ↦ (a i).val) l (𝓝 0))
    (hTemp : ∀ᶠ i in l, βstar ≤ β i ∧ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)) ≤ 1)
    (hHeal : ∀ᶠ i in l, (a i).val ^ (-(1 / 2 : ℝ)) ≤ (H i).val) :
    ∃ S : Set ι, S ∈ l ∧
      ∃ s : ∀ i : S, FockSpectralTrial (H i.val) (.hardSphere (a i.val)),
      ∃ e : S → ℝ,
        Tendsto e (comap (Subtype.val : S → ι) l) (𝓝 0) ∧
        Tendsto (fun i : S ↦ (s i).meanParticles / (H i.val).val ^ 3)
          (comap (Subtype.val : S → ι) l) (𝓝 1) ∧
        ∀ i : S, (s i).translationInvariantSpatialMeans ∧ Summable (s i).weightedSectorEnergy ∧
          (0 ≤ e i ∧ |(s i).meanParticles / (H i.val).val ^ 3 - 1| ≤ e i) ∧
          ((s i).rescaledFreeEnergy (hβpos i.val) / (H i.val).val ^ 3 + idealContinuumLogPressure (β i.val) / β i.val) /
            (a i.val).val ≤ localScatteringPolynomial (zetaThreeHalves * β i.val ^ (-(3 / 2 : ℝ))) 1 + e i :=
  exists_exchangeFilling_auxiliaryTrial_selection l (fun i ↦ .hardSphere (a i)) H β hβpos hβstar hu
    (R₀ := 1) (Eventually.of_forall fun i ↦ by change (a i).val ≤ 1 * (a i).val; rw [one_mul]) hTemp hHeal

end
end BoseEinstein
