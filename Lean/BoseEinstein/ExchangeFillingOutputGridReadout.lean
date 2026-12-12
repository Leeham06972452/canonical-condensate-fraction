import BoseEinstein.ExchangeFillingOutputPositionTrial
import BoseEinstein.LocalTorusSpectralBound
import BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower
import BoseEinstein.PositionWeightedMass

/-! The simultaneous multiple-count observable of the physical spectral auxiliary output. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped ENNReal

open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

/-- Position function giving the total occupancy of the multiply occupied selected subcells. -/
def exchangeGridMultipleCountTest (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (X : Configuration b) : ℝ :=
  ∑ k ∈ I, (localMultipleCount
    (localTorusPositionLift b.side ⁻¹' localHalfOpenCube (localGridOrigin base l k) l) X : ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The exact simultaneous auxiliary grid readout of a reblocked joint wave agrees with the
grid multiple count of the spectral Fock output constructed from its physical columns. -/
theorem exchangeFillingFockOfColumns_localGridMultipleCountMean_eq_joint
    {L : SideLength} {v : Interaction} {C : ℕ → Type} {Y I : ℕ → Type*}
    [∀ n, MeasurableSpace (Y n)] [∀ n, Countable (C n)] [∀ n, Countable (I n)]
    (ν : ∀ n, Measure (Y n)) [∀ n, IsFiniteMeasure (ν n)]
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ v)
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (posBasis : ∀ n, HilbertBasis (I n) ℂ (ConfigurationL2 ⟨n, L⟩))
    (spectatorBasis : ∀ n, HilbertBasis (C n) ℂ (Lp ℂ 2 (ν n)))
    (F : ∀ n, Lp ℂ 2 ((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n)))
    (hColumn : ∀ n i, (formEmbedding ⟨n, L⟩ v (u n i)).val = localExchangeOutputColumn (F n) (spectatorBasis n i))
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    FockSpectralTrial.localGridMultipleCountMean (L := L) (v := v)
      (exchangeFillingFockOfColumns (L := L) (v := v) (C := C) u hu hMass hNumber) base l cells =
      ∑' n, ∫ xy, exchangeGridMultipleCountTest ⟨n, L⟩ base l cells xy.1 * ‖F n xy‖ ^ 2
        ∂((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n)) := by
  unfold FockSpectralTrial.localGridMultipleCountMean
  apply tsum_congr
  intro n
  let b : Box := ⟨n, L⟩
  let Q (k : Fin 3 → ℤ) := localTorusPositionLift L ⁻¹' localHalfOpenCube (localGridOrigin base l k) l
  let N (k : Fin 3 → ℤ) (X : Configuration b) := (localMultipleCount (Q k) X : ℝ)
  let g := exchangeGridMultipleCountTest b base l cells
  have hQ (k : Fin 3 → ℤ) : MeasurableSet (Q k) := (measurePreserving_localTorusPositionLift L).measurable
    (measurableSet_localHalfOpenCube _ _)
  have hN (k : Fin 3 → ℤ) : Measurable (N k) :=
    (measurable_of_countable (fun j : ℕ ↦ (j : ℝ))).comp (measurable_localMultipleCount (hQ k))
  have hN₀ (k : Fin 3 → ℤ) (X : Configuration b) : 0 ≤ N k X := Nat.cast_nonneg _
  have hNB (k : Fin 3 → ℤ) (X : Configuration b) : N k X ≤ n := by
    change (localMultipleCount (Q k) X : ℝ) ≤ (n : ℝ)
    exact_mod_cast (localMultipleCount_le_labels (Q k) X).trans_eq (Fintype.card_fin n)
  have hg : Measurable g := Finset.measurable_fun_sum _ (fun k _ ↦ hN k)
  have hg₀ (X : Configuration b) : 0 ≤ g X := Finset.sum_nonneg (fun k _ ↦ hN₀ k X)
  have hgB (X : Configuration b) : g X ≤ (cells.card : ℝ) * n := by
    calc
      _ ≤ ∑ k ∈ cells, (n : ℝ) := Finset.sum_le_sum (fun k _ ↦ hNB k X)
      _ = _ := by simp
  have hSym (σ : Equiv.Perm (Fin n)) (X : Configuration b) : g (relabelConfiguration b σ X) = g X := by
    apply Finset.sum_congr rfl
    intro k _
    change N k (relabelConfiguration b σ X) = N k X
    change ((if 2 ≤ localNumber (Q k) (relabelConfiguration b σ X) then
      localNumber (Q k) (relabelConfiguration b σ X) else 0 : ℕ) : ℝ) =
      ((if 2 ≤ localNumber (Q k) X then localNumber (Q k) X else 0 : ℕ) : ℝ)
    exact congrArg (fun q : ℕ ↦ ((if 2 ≤ q then q else 0 : ℕ) : ℝ))
      (localNumber_relabelConfiguration b (Q k) σ X)
  have hRead (ψ : ConfigurationL2 b) : localTorusGridMultipleCountMean b base l cells ψ =
      ∫ X, g X * ‖ψ X‖ ^ 2 := by
    have hInt (k : Fin 3 → ℤ) := integrable_weighted_norm_sq (N k) (hN k) (hN₀ k) (hNB k) ψ
    unfold localTorusGridMultipleCountMean
    change (∑ k ∈ cells, ∫ X, N k X * ‖ψ X‖ ^ 2) = _
    rw [← integral_finsetSum _ (fun k _ ↦ hInt k)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X ↦ (Finset.sum_mul _ _ _).symm)
  have h := exchangeFillingFockOfColumns_weightedPositionTest_eq_joint u hu hMass hNumber n
    (posBasis n) (spectatorBasis n) (F n) (hColumn n) g hg hg₀ hgB hSym
  dsimp only at h
  let U := exchangeFillingFockOfColumns (L := L) (v := v) (C := C) u hu hMass hNumber
  change U.weightedSectorObservable (fun _ t ↦ t.localGridMultipleCountMean base l cells) n = _
  unfold FockSpectralTrial.weightedSectorObservable
  by_cases hn : 0 < U.numberWeight n
  · rw [dite_eq_left hn]
    dsimp only [U] at hn
    rw [dite_eq_left hn] at h
    rw [← h]
    refine congrArg (fun z ↦ U.numberWeight n * z) (tsum_congr (fun i ↦ ?_))
    exact congrArg (fun z ↦ (U.sector n hn).weight i * z) (hRead _)
  · rw [dite_eq_right hn]
    dsimp only [U] at hn
    rwa [dite_eq_right hn] at h

end
end BoseEinstein
