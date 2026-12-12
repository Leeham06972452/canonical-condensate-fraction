import BoseEinstein.DeletionTransportGoodSiteCoverage
import BoseEinstein.OpenArmConditionalLoss

/-! # Passing-site badness under the positive arm selection -/

namespace BoseEinstein

open GoodSiteRouting Set

noncomputable section

variable {I O V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Arm labels eligible to witness a loss from the specified short marks. -/
def deletionCandidateArms (pair : V → I) (C : Finset I) : Finset V :=
  Finset.univ.filter fun v ↦ pair v ∈ C

/-- Conditional on the passing-site candidates and the endpoints, every
simultaneous badness event pays one arm-selection factor per passing site.
The size of the full environment and the path length do not enter. -/
theorem deletionRetainedSite_selectionLoss_le (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) (before : Finset I) (C : S → Finset I)
    (pairing : I ≃ O) (incoming : I → Torus L) (outgoing : O → Torus L) (mark : I → Torus L) (pair : V → I)
    {K₀ : ℝ} (hSize : ∀ j : S, K₀ ≤ ((C j).card : ℝ)) (hBefore : ∀ j : S, C j ⊆ before)
    (hShort : ∀ j : S, ∀ i ∈ C j, mark i ∈ torusTrimmedMeshCell L j.val (1 / 4) ∧
      torusDistance L (mark i) (incoming i) ≤ torusMeshWidth L m / 8 ∧
      torusDistance L (mark i) (outgoing (pairing i)) ≤ torusMeshWidth L m / 8)
    (K : ℕ) (hCap : ∀ j : S, (deletionCandidateArms pair (C j)).card ≤ K)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (W : Finset V → ℝ) (hW : ∀ A, 0 < W A)
    (hStep : ∀ A v, v ∈ A → W A ≤ (3 / 2) * W (A.erase v)) :
    let weight (s : V → Bool) := cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s)
    let bad (s : V → Bool) (j : S) :=
      ((deletionRetainedSiteLabels L j.val (deletionFreePairsAfter before pair s)
        pairing incoming outgoing (torusMeshWidth L m)).card : ℝ) < K₀
    (∑ s : V → Bool, if ∀ j, bad s j then weight s else 0) / (∑ s, weight s) ≤
      ((K : ℝ) * (3 * q)) ^ S.card := by
  classical
  intro weight bad
  let candidates (j : S) := deletionCandidateArms pair (C j)
  have hDis : Pairwise (fun i j : S ↦ Disjoint (candidates i) (candidates j)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun v hv hw ↦ ?_
    have hi : pair v ∈ C i := (Finset.mem_filter.mp hv).2
    have hj : pair v ∈ C j := (Finset.mem_filter.mp hw).2
    have hDistinct : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    have hTrim := pairwise_disjoint_torusTrimmedMeshCell L hm (by norm_num : (0 : ℝ) ≤ 1 / 4) hDistinct
    exact Set.disjoint_left.mp hTrim (hShort i _ hi).1 (hShort j _ hj).1
  have hWeight (s : V → Bool) : 0 ≤ weight s :=
    mul_nonneg (cuttingLabelProbability_nonneg _ (fun _ ↦ hq₀) (fun _ ↦ by linarith) _) (hW _).le
  have hCover (s : V → Bool) : (∀ j, bad s j) → ∀ j, ∃ v ∈ candidates j, s v = true := by
    intro h j
    obtain ⟨v, hv, hs⟩ := deletionRetainedSite_bad_imp_selectedArm L hm j.val before (C j)
      pairing incoming outgoing mark pair s (hSize j) (hBefore j) (hShort j) (h j)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hs⟩
  have hSum : (∑ s : V → Bool, if ∀ j, bad s j then weight s else 0) ≤
      ∑ s : V → Bool, if ∀ j, ∃ v ∈ candidates j, s v = true then weight s else 0 := by
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : ∀ j, bad s j
    · simp only [ite_eq_left hs, ite_eq_left (hCover s hs), le_refl]
    · rw [ite_eq_right hs]
      split
      · exact hWeight s
      · exact le_rfl
  apply (div_le_div_of_nonneg_right hSum (Finset.sum_nonneg fun s _ ↦ hWeight s)).trans
  simpa only [Fintype.card_coe] using openArm_lossProbability_le hq₀ hq₁ W hW hStep candidates hDis K hCap

end
end BoseEinstein
