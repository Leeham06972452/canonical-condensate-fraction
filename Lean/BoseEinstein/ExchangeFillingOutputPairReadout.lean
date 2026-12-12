import BoseEinstein.ExchangeFillingOutputPositionTrial
import BoseEinstein.LocalTorusSpectralBound

/-! Exact local comparison interaction readout of the auxiliary partial trace. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open scoped Classical ENNReal

open private localTorusGridPeriodizedPair localTorusGridPeriodizedPair_comm sum_ordered_pairs_eq_two_mul
  from BoseEinstein.LocalTorusPhysicalBound

noncomputable section

/-- Local grid pair energy is invariant under relabeling within an auxiliary sector. -/
theorem localTorusGridPairEnergy_relabelConfiguration
    (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ))
    (v : Interaction) (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    localTorusGridPairEnergy b base l cells v (relabelConfiguration b σ X) =
      localTorusGridPairEnergy b base l cells v X := by
  cases v with
  | hardSphere a => rfl
  | bounded w =>
    let G (Y : Configuration b) (i j : Fin b.particles) := localTorusGridPeriodizedPair b base l cells w i j Y
    have hG (i j : Fin b.particles) : G (relabelConfiguration b σ X) i j = G X (σ i) (σ j) := by
      have hSupport :
          relabelConfiguration b σ X ∈ localTorusGridPairSupport b base l cells i j ↔
            X ∈ localTorusGridPairSupport b base l cells (σ i) (σ j) := by
        simp only [localTorusGridPairSupport, Set.mem_iUnion, Set.mem_ofPred_eq, relabelConfiguration_apply]
      unfold G localTorusGridPeriodizedPair
      simp only [indicator_apply, hSupport, relabelConfiguration_apply]
    have hDouble (Y : Configuration b) :
        (∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i, G Y i j) =
          2 * localTorusGridPairEnergy b base l cells (.bounded w) Y :=
      sum_ordered_pairs_eq_two_mul (G Y) (fun i j ↦ localTorusGridPeriodizedPair_comm b base l cells w i j Y)
    have hExpand (Y : Configuration b) :
        (∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i, G Y i j) =
          ∑ i : Fin b.particles, ∑ j : Fin b.particles, if j ≠ i then G Y i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show Finset.univ.erase i = Finset.univ.filter (fun j : Fin b.particles ↦ j ≠ i) by
        ext j
        simp, Finset.sum_filter]
    have h := calc
      2 * localTorusGridPairEnergy b base l cells (.bounded w) (relabelConfiguration b σ X) =
          ∑ i : Fin b.particles, ∑ j : Fin b.particles,
            if j ≠ i then G (relabelConfiguration b σ X) i j else 0 :=
        (hDouble _).symm.trans (hExpand _)
      _ = ∑ i : Fin b.particles, ∑ j : Fin b.particles,
            if σ j ≠ σ i then G X (σ i) (σ j) else 0 := by
        simp_rw [hG, σ.injective.ne_iff]
      _ = ∑ i : Fin b.particles, ∑ j : Fin b.particles, if j ≠ i then G X i j else 0 := by
        calc
          _ = ∑ i : Fin b.particles, ∑ j : Fin b.particles, if j ≠ σ i then G X (σ i) j else 0 :=
            Finset.sum_congr rfl (fun i _ ↦ Equiv.sum_comp σ (fun j ↦ if j ≠ σ i then G X (σ i) j else 0))
          _ = _ := Equiv.sum_comp σ (fun i ↦ ∑ j : Fin b.particles, if j ≠ i then G X i j else 0)
      _ = 2 * localTorusGridPairEnergy b base l cells (.bounded w) X :=
        (hExpand X).symm.trans (hDouble X)
    linarith only [h]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The auxiliary grid interaction expectation of the spectral output is exactly
the continuous position expectation of its actual joint wave. -/
theorem exchangeFillingFockOfColumns_localGridPairEnergyMean_eq_joint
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
    FockSpectralTrial.localGridPairEnergyMean (L := L) (v := v)
      (exchangeFillingFockOfColumns (L := L) (v := v) (C := C) u hu hMass hNumber) base l cells =
      ∑' n, ∫ xy, localTorusGridPairEnergy ⟨n, L⟩ base l cells v xy.1 * ‖F n xy‖ ^ 2
        ∂((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n)) := by
  unfold FockSpectralTrial.localGridPairEnergyMean
  apply tsum_congr
  intro n
  let b : Box := ⟨n, L⟩
  let g := localTorusGridPairEnergy b base l cells v
  obtain ⟨D, _, hD⟩ := v.pairEnergy_bounded b
  have hg := measurable_localTorusGridPairEnergy b base l cells v
  have hg₀ := localTorusGridPairEnergy_nonneg b base l cells v
  have hgD (X : Configuration b) : g X ≤ D :=
    (localTorusGridPairEnergy_le_pairEnergy b base l cells v X).trans (hD X)
  have h := exchangeFillingFockOfColumns_weightedPositionTest_eq_joint u hu hMass hNumber n
    (posBasis n) (spectatorBasis n) (F n) (hColumn n) g hg hg₀ hgD
    (fun σ X ↦ localTorusGridPairEnergy_relabelConfiguration b base l cells v σ X)
  exact h

end
end BoseEinstein
