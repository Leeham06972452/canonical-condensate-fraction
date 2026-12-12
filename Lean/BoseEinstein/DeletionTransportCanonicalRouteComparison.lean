import BoseEinstein.DeletionTransportActualRouteComparison
import BoseEinstein.DeletionTransportOrderedRemainder
import BoseEinstein.DeletionTransportTerminalMixtureComparison

/-! # The two actual route changes on the canonical tagged remainder -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
variable (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b t.frozen
local notation "D" => subperiodSplitRecordedMarkSet b t.frozen t.selection
local notation "Free" => CanonicalFreeMarks D
local notation "Left" => CanonicalAvailableAnchors D t.leftAssignment
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b t.frozen t.selection
local notation "root" => canonicalSubperiodFreeRoot b t
local notation "Names[" i "]" => ({a : Free // a ≠ root} ≃ {a : Left // a ≠ i})

/-- Delete a specified retained pair, put back the fixed nonretained
positions, and read out one choice of the surviving canonical names. -/
def deletionCanonicalNamedRouteReadout (k : A ↪ Left) (a₀ : A)
    (held : {j : Left // j ∉ Set.range k} → Pos) (z : Obs) (fixed : Fixed → Pos)
    (n : Names[k a₀]) (u : A → Pos) : SubperiodRemainder b :=
  canonicalSubperiodReadoutDeletedPair b t (k a₀) n
    (z, fixed, deletionAmbientRemainder k a₀ held (deletionRetainedRemainder a₀ u))

omit [Fintype A] [DecidableEq A] in
theorem measurable_deletionCanonicalNamedRouteReadout (k : A ↪ Left) (a₀ : A)
    (held : {j : Left // j ∉ Set.range k} → Pos) (z : Obs) (fixed : Fixed → Pos)
    (n : Names[k a₀]) :
    Measurable (deletionCanonicalNamedRouteReadout b t k a₀ held z fixed n) :=
  (measurable_canonicalSubperiodReadoutDeletedPair b t (k a₀) n).comp
    (measurable_const.prodMk (measurable_const.prodMk
      ((measurable_deletionAmbientRemainder k a₀ held).comp (measurable_deletionRetainedRemainder a₀))))

/-- The finite positive law projected onto the tagged canonical remainder
using a uniformly sampled surviving name assignment. -/
def deletionCanonicalUniformRouteLaw (k : A ↪ Left) (a₀ : A)
    (held : {j : Left // j ∉ Set.range k} → Pos) (z : Obs) (fixed : Fixed → Pos)
    (P : Measure (A → Pos)) [IsFiniteMeasure P] : SignedMeasure (SubperiodRemainder b) :=
  (Fintype.card Names[k a₀] : ℝ)⁻¹ •
    ∑ n : Names[k a₀], (P.map (deletionCanonicalNamedRouteReadout b t k a₀ held z fixed n)).toSignedMeasure

set_option maxHeartbeats 900000 in
/-- With the same sampled physical route and the same normalized edge
targets, the two exact tilted deletion laws on the canonical tags differ
by the endpoint exclusion error. This statement includes the uniformly
renamed surviving free pairs and the already exposed positions. -/
theorem deletionCanonicalActualRouteTilts_totalVariation_le (mark : Fin (m + 1) ↪ A)
    (k : A ↪ Left) (held : {i : Left // i ∉ Set.range k} → Pos) (z : Obs) (fixed : Fixed → Pos)
    (anchor : A → Pos) (f : A → Pos → ℝ) (g : Fin m → Pos → ℝ)
    {r s M C η : ℝ} {d : ℕ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i))
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hfPoint : ∀ a x, f a x ≤ M)
    (hfSupp : ∀ a x, f a x ≠ 0 → torusDistance b.side (anchor a) x ≤ 6 * r)
    (hgDom : ∀ i x, g i x ≤ C * f (mark i.castSucc) x ∧ g i x ≤ C * f (mark i.succ) x)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors b.side anchor (50 * r) a).card ≤ d)
    (hSmall : 0 < 1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3)))
    (hη : M * (4 * Real.pi * s ^ 3) / (1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3))) ≤ η)
    (hη₁ : η < 1) :
    let S := deletionOrderedRouteSupport mark
    let μ : Measure Pos := volume
    let μA := Measure.pi (fun _ : A ↦ μ)
    let bad := fun x y ↦ torusDistance b.side x y ≤ s
    let F := deletionCompleteGibbsWeight bad f
    let π := μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA F u))
    let R₁ := deletionSectionLikelihood (fun _ : A ↦ μ) S F
      (deletionCompleteGibbsWeight bad (deletionRouteChange1 mark f g))
    let R₂ := deletionSectionLikelihood (fun _ : A ↦ μ) S F
      (deletionCompleteGibbsWeight bad (deletionRouteChange2 mark f g))
    let P₁ := π.withDensity (fun u ↦ ENNReal.ofReal (R₁ u))
    let P₂ := π.withDensity (fun u ↦ ENNReal.ofReal (R₂ u))
    let ε := M * (d : ℝ) * (4 * Real.pi * s ^ 3)
    IsProbabilityMeasure π →
    ∃ (hP₁ : IsFiniteMeasure P₁) (hP₂ : IsFiniteMeasure P₂),
      SignedMeasure.totalVariation
        (@deletionCanonicalUniformRouteLaw A b t k (mark 0) held z fixed P₁ hP₁ -
          @deletionCanonicalUniformRouteLaw A b t k (mark (Fin.last m)) held z fixed P₂ hP₂)
        Set.univ ≤ ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
  classical
  intro S μ μA bad F π R₁ R₂ P₁ P₂ ε hπ
  let fullMark := mark.trans k
  let ℓ := deletionRouteComplementEquiv fullMark
  let E := {a // a ∉ S} → Pos
  let Z := E × (Fin m → Pos)
  let ordered := deletionOrderedRouteSplit mark Pos
  let w₁ : Z → ({a // a ≠ fullMark 0} → Pos) := fun p ↦
    deletionAmbientRemainder k (mark 0) held (deletionOrderedFirstRemainder mark 0 p)
  let w₂ : Z → ({a // a ≠ fullMark (Fin.last m)} → Pos) := fun p ↦
    deletionAmbientRemainder k (mark (Fin.last m)) held (deletionOrderedLastRemainder mark 0 p)
  let read₁ (n : Names[k (mark 0)]) (p : Z) :=
    canonicalSubperiodReadoutDeletedPair b t (fullMark 0) n (z, fixed, w₁ p)
  let read₂ (n : Names[k (mark (Fin.last m))]) (p : Z) :=
    canonicalSubperiodReadoutDeletedPair b t (fullMark (Fin.last m)) n (z, fixed, w₂ p)
  have hRead₁ (n : Names[k (mark 0)]) : Measurable (read₁ n) :=
    (measurable_canonicalSubperiodReadoutDeletedPair b t _ n).comp
      (measurable_const.prodMk (measurable_const.prodMk
        ((measurable_deletionAmbientRemainder k (mark 0) held).comp (measurable_deletionOrderedFirstRemainder mark 0))))
  have hSame (n : Names[k (mark 0)]) : read₁ n = read₂ (n.trans ℓ) := by
    funext p
    exact canonicalSubperiodReadoutDeletedPair_reindex b t _ _ ℓ n z fixed (w₁ p) (w₂ p)
      (deletionAmbientOrderedRemainders_match mark k held 0 p)
  have ht₁ : Measurable (Prod.map id Fin.tail : E × (Fin (m + 1) → Pos) → Z) :=
    measurable_id.prodMap (Measurable.of_eval fun i ↦ measurable_pi_apply i.succ)
  have ht₂ : Measurable (Prod.map id Fin.init : E × (Fin (m + 1) → Pos) → Z) :=
    measurable_id.prodMap (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)
  have hCompare {Y : Type} [MeasurableSpace Y] (φ : Z → Y) (hφ : Measurable φ) :
      let Q₁ := P₁.map (φ ∘ Prod.map id Fin.tail ∘ ordered)
      let Q₂ := P₂.map (φ ∘ Prod.map id Fin.init ∘ ordered)
      ∃ (hQ₁ : IsFiniteMeasure Q₁) (hQ₂ : IsFiniteMeasure Q₂),
        SignedMeasure.totalVariation
          (@Measure.toSignedMeasure _ _ Q₁ hQ₁ - @Measure.toSignedMeasure _ _ Q₂ hQ₂) Set.univ ≤
            ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) :=
    deletionActualRouteTilts_totalVariation_torus_le b.side mark anchor f g hs hsr hM hC
      hf hg hfPoint hfSupp hgDom hCap hSmall hη hη₁ φ hφ hπ
  obtain ⟨hFin₁, hFin₂, _⟩ := hCompare (fun _ ↦ ()) measurable_const
  have hP₁ : IsFiniteMeasure P₁ := by
    have h := hFin₁.measure_univ_lt_top
    change (P₁.map ((fun _ : Z ↦ ()) ∘ Prod.map id Fin.tail ∘ ordered)) Set.univ < ⊤ at h
    rw [Measure.map_apply (measurable_const.comp (ht₁.comp ordered.measurable)) MeasurableSet.univ,
      Set.preimage_univ] at h
    exact ⟨h⟩
  have hP₂ : IsFiniteMeasure P₂ := by
    have h := hFin₂.measure_univ_lt_top
    change (P₂.map ((fun _ : Z ↦ ()) ∘ Prod.map id Fin.init ∘ ordered)) Set.univ < ⊤ at h
    rw [Measure.map_apply (measurable_const.comp (ht₂.comp ordered.measurable)) MeasurableSet.univ,
      Set.preimage_univ] at h
    exact ⟨h⟩
  refine ⟨hP₁, hP₂, ?_⟩
  let rename : Names[k (mark 0)] ≃ Names[k (mark (Fin.last m))] :=
    Equiv.equivCongr (Equiv.refl _) ℓ
  let Q₁ (n : Names[k (mark 0)]) := (P₁.map (deletionCanonicalNamedRouteReadout b t k (mark 0)
    held z fixed n)).toSignedMeasure
  let Q₂ (n : Names[k (mark (Fin.last m))]) := (P₂.map (deletionCanonicalNamedRouteReadout b t k (mark (Fin.last m))
    held z fixed n)).toSignedMeasure
  have hPoint (n : Names[k (mark 0)]) :
      SignedMeasure.totalVariation (Q₁ n - Q₂ (rename n)) Set.univ ≤
        ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
    obtain ⟨_, _, h⟩ := hCompare (read₁ n) (hRead₁ n)
    have hMap₁ : deletionCanonicalNamedRouteReadout b t k (mark 0) held z fixed n =
        read₁ n ∘ Prod.map id Fin.tail ∘ ordered := by
      funext u
      exact congrArg (fun a ↦ canonicalSubperiodReadoutDeletedPair b t (k (mark 0)) n
        (z, fixed, deletionAmbientRemainder k (mark 0) held a))
        (deletionOrderedFirstRemainder_eq_delete mark 0 u).symm
    have hMap₂ : deletionCanonicalNamedRouteReadout b t k (mark (Fin.last m)) held z fixed (rename n) =
        read₁ n ∘ Prod.map id Fin.init ∘ ordered := by
      rw [hSame n]
      funext u
      exact congrArg (fun a ↦ canonicalSubperiodReadoutDeletedPair b t (k (mark (Fin.last m)))
        (n.trans ℓ) (z, fixed, deletionAmbientRemainder k (mark (Fin.last m)) held a))
        (deletionOrderedLastRemainder_eq_delete mark 0 u).symm
    have hEq₁ : Q₁ n = (P₁.map (read₁ n ∘ Prod.map id Fin.tail ∘ ordered)).toSignedMeasure :=
      congrArg (fun θ : (A → Pos) → SubperiodRemainder b ↦ (P₁.map θ).toSignedMeasure) hMap₁
    have hEq₂ : Q₂ (rename n) = (P₂.map (read₁ n ∘ Prod.map id Fin.init ∘ ordered)).toSignedMeasure :=
      congrArg (fun θ : (A → Pos) → SubperiodRemainder b ↦ (P₂.map θ).toSignedMeasure) hMap₂
    rw [hEq₁, hEq₂]
    exact h
  let N := Fintype.card Names[k (mark 0)]
  let w : ℝ := (N : ℝ)⁻¹
  let gap := ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε))
  change SignedMeasure.totalVariation
    (w • (∑ n, Q₁ n) - (Fintype.card Names[k (mark (Fin.last m))] : ℝ)⁻¹ •
      (∑ n, Q₂ n)) Set.univ ≤ gap
  rw [← Fintype.card_congr rename, ← rename.sum_comp Q₂]
  change SignedMeasure.totalVariation
    (w • (∑ n, Q₁ n) - w • (∑ n, Q₂ (rename n))) Set.univ ≤ gap
  simp only [Finset.smul_sum]
  apply deletionWeightedMixture_totalVariation_le Finset.univ (fun _ ↦ w) Q₁ (Q₂ ∘ rename) gap
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ (fun n _ ↦ hPoint n)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (N : ℝ) * (N : ℝ)⁻¹ ≤ 1
  by_cases hN : N = 0
  · simp [hN]
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [mul_inv_cancel₀ hNr]

end
end BoseEinstein
