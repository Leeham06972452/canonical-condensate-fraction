import BoseEinstein.LocalTorusCellBound
import BoseEinstein.LocalGridMeasureAssembly

/-!
# Multiple occupation on a physical torus grid
-/

namespace BoseEinstein

open Function MeasureTheory Set
open scoped Classical ContDiff

noncomputable section

/-- Configurations in which both labels lie in one of the selected grid cells. -/
def localTorusGridPairSupport (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ))
    (i j : Fin b.particles) : Set (Configuration b) :=
  ⋃ k ∈ I, {X | localTorusPositionLift b.side (X i) ∈ localHalfOpenCube (localGridOrigin base l k) l ∧
    localTorusPositionLift b.side (X j) ∈ localHalfOpenCube (localGridOrigin base l k) l}

theorem measurableSet_localTorusGridPairSupport (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (i j : Fin b.particles) : MeasurableSet (localTorusGridPairSupport b base l I i j) := by
  have hLift := (measurePreserving_localTorusPositionLift b.side).measurable
  have hPosition (k : Fin b.particles) : Measurable (fun X : Configuration b ↦ localTorusPositionLift b.side (X k)) :=
    hLift.comp (measurable_pi_apply k)
  unfold localTorusGridPairSupport
  exact I.measurableSet_biUnion (fun _ _ ↦ ((hPosition i) (measurableSet_localHalfOpenCube _ _)).inter
    ((hPosition j) (measurableSet_localHalfOpenCube _ _)))

set_option maxHeartbeats 1600000 in
/-- The integrated multiple-occupation estimate for smooth physical waves on
a torus grid whose enlarged cells lie in the chosen fundamental box. -/
theorem exists_localTorusMultipleGrid_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) {n : ℕ} (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      let b := localTorusSliceBox L n
      ∀ (ψ : Configuration b → ℂ) (high low : Fin (n + 1) → Configuration b → ℂ),
      (∀ i, ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ high i (projectConfiguration b X))) →
      (∀ i, ContDiff ℝ ∞ (fun X : LiftedConfiguration b ↦ low i (projectConfiguration b X))) →
      (∀ i X, ψ X = high i X + low i X) →
      ∀ W : Fin (n + 1) → Fin (n + 1) → Configuration b → ℝ,
      (∀ i j, Measurable (W i j)) → (∀ i j, ∃ D : ℝ, ∀ X, ‖W i j X‖ ≤ D) →
      (∀ i j X, 0 ≤ W i j X) →
      (∀ i j, i ≠ j → ∀ X, X ∈ localTorusGridPairSupport b base l I i j →
        localScaledRadialPotential f u (localTorusPositionLift L (X j)) (localTorusPositionLift L (X i)) *
          ‖ψ X‖ ^ 2 ≤ W i j X) →
      (u / l ^ 3) * (∑ k ∈ I, ∫ X, (localMultipleCount
        (localTorusPositionLift L ⁻¹' localHalfOpenCube (localGridOrigin base l k) l) X : ℝ) * ‖ψ X‖ ^ 2) ≤
        A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, ∫ X, W i j X) +
        B * (∑ i, ∫ X, torusPositionDerivativeSq b i 1 (high i) X) +
        (C * u / l) * (∑ i, ∫ X, torusPositionLowMoment b i l (low i) X) := by
  obtain ⟨A, B, C, hA, hB, hC, hCell⟩ := exists_localTorusMultipleCell_bound f hf hf₀ hM hSupp hPos
  refine ⟨A, B, 343 * C, hA, hB, mul_nonneg (by norm_num) hC, ?_⟩
  intro L n base I l u hl hu hul hRad hFit b ψ high low hHigh hLow hSplit W hMW hBW hW₀ hComp
  let lift := localTorusPositionLift L
  let Q (k : Fin 3 → ℤ) := lift ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  let E (k : Fin 3 → ℤ) := lift ⁻¹' localGridEnlargedCube (localGridOrigin base l k) l
  let D (i : Fin (n + 1)) := torusPositionDerivativeSq b i 1 (high i)
  let F (i : Fin (n + 1)) := torusPositionLowMoment b i l (low i)
  let U (k : Fin 3 → ℤ) := ∑ i, ∫ X, if X i ∈ Q k then
    (selectedCellPartner (localCellLabels (Q k) X) i).elim 0 (fun j ↦ W i j X) else 0
  let K (k : Fin 3 → ℤ) := ∑ i, ∫ X, if X i ∈ Q k then D i X else 0
  let G (k : Fin 3 → ℤ) := ∑ i, ∫ X, if X i ∈ E k then F i X else 0
  let N (k : Fin 3 → ℤ) := ∫ X, (localMultipleCount (Q k) X : ℝ) * ‖ψ X‖ ^ 2
  let _ : IsFiniteMeasure (volume : Measure (Configuration b)) := ⟨by
    rw [configuration_volume_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hLift : Measurable lift := (measurePreserving_localTorusPositionLift L).measurable
  have hPosition (i : Fin (n + 1)) : Measurable (fun X : Configuration b ↦ lift (X i)) :=
    hLift.comp (measurable_pi_apply i)
  have hW (i j : Fin (n + 1)) : Integrable (W i j) := by
    obtain ⟨M, hM⟩ := hBW i j
    exact (integrable_const M).mono' (hMW i j).aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := hLift (measurableSet_localHalfOpenCube _ _)
  have hDisjoint : Pairwise (fun a b ↦ Disjoint (Q a) (Q b)) := fun _ _ hab ↦
    (pairwise_disjoint_localGridCells base hl hab).preimage lift
  have hPair : (∑ k ∈ I, U k) ≤ ∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, ∫ X, W i j X :=
    sum_localCellPartnerIntegrals_le I Q hQ hDisjoint W hW hW₀
  have hD (i : Fin (n + 1)) : Integrable (D i) :=
    integrable_configurationPositionIteratedDerivative_norm_sq b i 1 (high i) (hHigh i)
  have hF (i : Fin (n + 1)) : Integrable (F i) := integrable_torusPositionLowMoment b i l (low i) (hLow i)
  have hK : (∑ k ∈ I, K k) ≤ ∑ i, ∫ X, D i X := by
    dsimp only [K]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _ ↦ sum_localGridKinetic_integrals_le base hl I
      (fun X : Configuration b ↦ lift (X i)) (hPosition i) (D i) (hD i) (fun _ ↦ sq_nonneg _))
  have hG : (∑ k ∈ I, G k) ≤ 343 * ∑ i, ∫ X, F i X := by
    dsimp only [G]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ sum_localGridEnlarged_integrals_le base hl I
      (fun X : Configuration b ↦ lift (X i)) (hPosition i) (F i) (hF i)
      (torusPositionLowMoment_nonneg b i l (low i)))
  have hOne (k : Fin 3 → ℤ) (hk : k ∈ I) :
      (u / l ^ 3) * N k ≤ A * U k + B * K k + (C * u / l) * G k :=
    hCell L (localGridOrigin base l k) hl hu hul hRad (hFit k hk) ψ high low hHigh hLow hSplit W hMW hBW
      (fun i j hij X hi hj ↦ hComp i j hij X (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, hi, hj⟩⟩))
  have hSum := Finset.sum_le_sum (s := I) hOne
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  apply hSum.trans
  calc
    _ ≤ A * (∑ i, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, ∫ X, W i j X) +
        B * (∑ i, ∫ X, D i X) + (C * u / l) * (343 * ∑ i, ∫ X, F i X) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPair hA) (mul_le_mul_of_nonneg_left hK hB))
        (mul_le_mul_of_nonneg_left hG (div_nonneg (mul_nonneg hC hu.le) hl.le))
    _ = _ := by
      change A * _ + B * _ + (C * u / l) * (343 * (∑ i, ∫ X, F i X)) =
        A * _ + B * _ + (343 * C * u / l) * (∑ i, ∫ X, F i X)
      ring

end
end BoseEinstein
