import BoseEinstein.CanonicalShortProbeFreeCycleSplit

/-! Reduction of the free short-profile integral to one physical cycle at a time. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem freePermutationLoopMeasure_empty_univ (L : SideLength) (t : ℝ)
    (σ : Equiv.Perm (Fin 0)) : freePermutationLoopMeasure (⟨0, L⟩ : Box) t σ univ = 1 := by
  let b : Box := ⟨0, L⟩
  let _ : IsEmpty (Direction b) := by dsimp only [Direction, b]; infer_instance
  have hWeight (p : LoopPathSample b) : freeLoopSampleWeight b t σ p = 1 := by
    simp [freeLoopSampleWeight, freeLoopBranchWeight, displacementPDF]
  have hVolume : (volume : Measure (Configuration b)) univ = 1 := by
    rw [show (volume : Measure (Configuration b)) = Measure.pi
      (fun _ : Fin 0 ↦ (volume : Measure (Torus L))) from rfl, Measure.pi_empty_univ]
  have hEndpoints : EndpointVolume b univ = 1 := by
    change ((volume : Measure (Configuration b)).prod volume) univ = 1
    rw [← Set.univ_prod_univ, Measure.prod_prod, hVolume, one_mul]
  have hBranch : loopBranchReference b univ = 1 := by
    have hName : (Measure.count : Measure (Direction b → ℤ)) univ = 1 := by
      rw [show (univ : Set (Direction b → ℤ)) = {0} from
        (Set.eq_univ_of_forall fun x ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x 0)).symm,
        Measure.count_singleton]
    rw [loopBranchReference, ← Set.univ_prod_univ, Measure.prod_prod, hName, measure_univ, mul_one]
  change freePermutationLoopMeasure b t σ univ = 1
  rw [freePermutationLoopMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [hWeight, lintegral_const, one_mul]
  rw [loopPathReference, ← Set.univ_prod_univ, Measure.prod_prod, hEndpoints, one_mul,
    ← Set.univ_prod_univ, Measure.prod_prod, hBranch, one_mul]

private theorem fullCycleMeasureWeight_prod_eq_type_prod {N : ℕ} (σ : Equiv.Perm (Fin N))
    (f : ℕ → ℝ≥0∞) :
    (∏ S ∈ canonicalShortCycleSets σ N, f S.card) = ((canonicalFullCycleType σ).map f).prod := by
  rw [canonicalFullCycleType, Multiset.map_map]
  rfl

set_option maxHeartbeats 1200000 in
/-- An arbitrary one-cycle upper mass bound lifts to the product bound for
all free closed cycles, with exactly one factor for each physical cycle.
The phase-time occupation in both sides is that of the same actual paths. -/
theorem lintegral_freeFullCycleProbeProduct_le_of_singleCycle (L : SideLength) (T : Temperature)
    {D : Set (Torus L)} (hD : MeasurableSet D) (field : ℝ) (A : ℕ → ℝ≥0∞)
    (hSingle : ∀ d : ℕ, 0 < d → ∀ κ : Equiv.Perm (Fin d),
      canonicalShortCycleSets κ d = {Finset.univ} →
      (∫⁻ p, ENNReal.ofReal (Real.exp
        (field * canonicalCycleProbeCount (⟨d, L⟩ : Box) T D Finset.univ (κ, p)) - 1)
        ∂freePermutationLoopMeasure (⟨d, L⟩ : Box) (T.val⁻¹ / 2) κ) ≤ A d)
    (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (∫⁻ p, ∏ s ∈ canonicalShortCycleSets σ N, ENNReal.ofReal
      (Real.exp (field * canonicalCycleProbeCount (⟨N, L⟩ : Box) T D s (σ, p)) - 1)
      ∂freePermutationLoopMeasure (⟨N, L⟩ : Box) (T.val⁻¹ / 2) σ) ≤
      ((canonicalFullCycleType σ).map A).prod := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · subst N
      have hSets : canonicalShortCycleSets σ 0 = ∅ := by simp [canonicalShortCycleSets]
      rw [← fullCycleMeasureWeight_prod_eq_type_prod, hSets, Finset.prod_empty]
      simp only [Finset.prod_empty, lintegral_const, one_mul, freePermutationLoopMeasure_empty_univ, le_rfl]
    let b : Box := ⟨N, L⟩
    let C := canonicalShortCycleSets σ N
    let s := canonicalCycleLabels σ ⟨0, Nat.pos_of_ne_zero hN⟩
    have hs : s ∈ C := Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le σ _⟩, rfl⟩
    have hs₀ : 0 < s.card := Finset.card_pos.mpr ⟨_, mem_canonicalCycleLabels.mpr Equiv.Perm.SameCycle.rfl⟩
    obtain ⟨e, τ, κ, hb, hc, hRest, hSel, hOne⟩ := exists_freeCycleSplit σ hs
    let d := s.card
    let m := N - d
    let R := canonicalShortCycleSets τ m
    let S := canonicalShortCycleSets κ d
    change R.image (Finset.map (bathLabelEmbedding e)) = C.erase s at hRest
    change S = {Finset.univ} at hOne
    have hIH := ih m (by dsimp only [m, d]; omega) τ
    have hDim := hSingle d hs₀ κ hOne
    let W (s : Finset (Fin N)) (p : LoopPathSample b) :=
      ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount b T D s (σ, p)) - 1)
    have hBreak (p : LoopPathSample b) :
        (∏ u ∈ C, W u p) =
          (∏ u ∈ R, W (u.map (bathLabelEmbedding e)) p) *
            ∏ u ∈ S, W (u.map (probeSelectedEmbedding e)) p := by
      have hR : (∏ u ∈ C.erase s, W u p) = ∏ u ∈ R, W (u.map (bathLabelEmbedding e)) p := by
        rw [← hRest, Finset.prod_image (fun _ _ _ _ he ↦ Finset.map_injective _ he)]
      rw [← hR, hOne, Finset.prod_singleton, hSel, Finset.prod_erase_mul _ _ hs]
    change (∫⁻ p, ∏ u ∈ C, W u p ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) σ) ≤ _
    simp_rw [hBreak]
    rw [lintegral_shortProbeFreeCycleProducts_eq_mul b T hD field e σ τ κ hb hc R S]
    have hS : (∫⁻ p, ∏ u ∈ S, ENNReal.ofReal
        (Real.exp (field * canonicalCycleProbeCount (b.withParticles d) T D u (κ, p)) - 1)
        ∂freePermutationLoopMeasure (b.withParticles d) (T.val⁻¹ / 2) κ) ≤ A d := by
      rw [hOne]
      simpa only [Finset.prod_singleton] using hDim
    refine (mul_le_mul' hIH hS).trans_eq ?_
    rw [← fullCycleMeasureWeight_prod_eq_type_prod τ, ← fullCycleMeasureWeight_prod_eq_type_prod σ]
    have hCards : (∏ u ∈ R, A u.card) = ∏ u ∈ C.erase s, A u.card := by
      rw [← hRest, Finset.prod_image (fun _ _ _ _ he ↦ Finset.map_injective _ he)]
      exact Finset.prod_congr rfl fun u _ ↦ congrArg A (Finset.card_map _).symm
    rw [hCards, Finset.prod_erase_mul _ _ hs]

end
end BoseEinstein
