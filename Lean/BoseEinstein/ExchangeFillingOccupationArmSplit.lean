import BoseEinstein.ExchangeFillingNativeOccupationWave
import BoseEinstein.LocalExchangeOutputMarginal

/-! Measure-preserving extraction of one arm of an occupation sector. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {S : Type*} {X : S → Type*} [∀ s, MeasurableSpace (X s)]

/-- The spectator configurations of the arms other than the selected arm. -/
abbrev ExchangeSectorSpectators (k : S → ℕ) (s : S) :=
  ∀ j : {j : S // j ≠ s}, Fin (k j.val) → X j.val

variable [Fintype S]

/-- The ordinary product of all spectator arm measures. -/
def exchangeSectorSpectatorMeasure (μ : ∀ s, Measure (X s)) (k : S → ℕ) (s : S) :
    Measure (ExchangeSectorSpectators (X := X) k s) :=
  Measure.pi (fun j : {j : S // j ≠ s} ↦ Measure.pi fun _ : Fin (k j.val) ↦ μ j.val)

instance (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)] (k : S → ℕ) (s : S) :
    IsFiniteMeasure (exchangeSectorSpectatorMeasure μ k s) := by
  unfold exchangeSectorSpectatorMeasure
  infer_instance

private abbrev exchangeSectorSelectedUnique (s : S) : Unique {j : S // j = s} :=
  ⟨⟨⟨s, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩

/-- Factor one occupation arm from the remaining spectator configurations. -/
def exchangeSectorArmSplit (k : S → ℕ) (s : S) :
    ExchangeSectorPositions X k ≃ᵐ ((Fin (k s) → X s) × ExchangeSectorSpectators (X := X) k s) := by
  let U (j : S) := Fin (k j) → X j
  letI : Unique {j : S // j = s} := exchangeSectorSelectedUnique s
  exact (MeasurableEquiv.piEquivPiSubtypeProd U (fun j ↦ j = s)).trans
    ((MeasurableEquiv.piUnique (fun j : {j : S // j = s} ↦ U j.val)).prodCongr (MeasurableEquiv.refl _))

omit [Fintype S] in
theorem exchangeSectorArmSplit_fst (k : S → ℕ) (s : S) (x : ExchangeSectorPositions X k) :
    (exchangeSectorArmSplit k s x).1 = x s := rfl

omit [Fintype S] in
theorem exchangeSectorArmSplit_symm_selected (k : S → ℕ) (s : S)
    (z : (Fin (k s) → X s) × ExchangeSectorSpectators (X := X) k s) :
    (exchangeSectorArmSplit k s).symm z s = z.1 :=
  congrArg Prod.fst ((exchangeSectorArmSplit k s).apply_symm_apply z)

set_option maxHeartbeats 1100000 in
/-- The split preserves the actual occupation position measure, including
vacuum arms. -/
theorem measurePreserving_exchangeSectorArmSplit (μ : ∀ s, Measure (X s))
    [∀ s, IsFiniteMeasure (μ s)] (k : S → ℕ) (s : S) :
    MeasurePreserving (exchangeSectorArmSplit (X := X) k s) (exchangeSectorMeasure μ k)
      ((Measure.pi fun _ : Fin (k s) ↦ μ s).prod (exchangeSectorSpectatorMeasure μ k s)) := by
  let U (j : S) := Fin (k j) → X j
  let D (j : S) : Measure (U j) := Measure.pi fun _ : Fin (k j) ↦ μ j
  let sel := exchangeSectorSelectedUnique s
  let hSplit := measurePreserving_piEquivPiSubtypeProd D (fun j ↦ j = s)
  have hFintype : Subtype.fintype (fun j : S ↦ j = s) = @Unique.fintype {j : S // j = s} sel :=
    Subsingleton.elim _ _
  have hSplit' := hSplit
  rw [hFintype] at hSplit'
  let : Unique {j : S // j = s} := sel
  have hSel := measurePreserving_piUnique (fun j : {j : S // j = s} ↦ D j.val)
  exact (hSel.prod (MeasurePreserving.id (exchangeSectorSpectatorMeasure μ k s))).comp hSplit'

/-- The grouped physical wave in the chosen arm and spectator coordinates. -/
def exchangeSectorArmWave (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)] (k : S → ℕ) (s : S) :
    ExchangeSectorL2 μ k →ₗᵢ[ℂ]
      Lp ℂ 2 ((Measure.pi fun _ : Fin (k s) ↦ μ s).prod (exchangeSectorSpectatorMeasure μ k s)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ ((measurePreserving_exchangeSectorArmSplit μ k s).symm (exchangeSectorArmSplit k s))

theorem exchangeSectorArmWave_ae (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
    (k : S → ℕ) (s : S) (u : ExchangeSectorL2 μ k) :
    exchangeSectorArmWave μ k s u =ᵐ[
      (Measure.pi fun _ : Fin (k s) ↦ μ s).prod (exchangeSectorSpectatorMeasure μ k s)]
        (fun z ↦ u ((exchangeSectorArmSplit k s).symm z)) :=
  Lp.coeFn_compMeasurePreserving u ((measurePreserving_exchangeSectorArmSplit μ k s).symm (exchangeSectorArmSplit k s))

/-- Support restrictions that depend only on the selected arm pass exactly
to the Cartesian output wave used for its partial trace. -/
theorem exchangeSectorArmWave_ae_support (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]
    (k : S → ℕ) (s : S) (u : ExchangeSectorL2 μ k) (P : (Fin (k s) → X s) → Prop)
    (hSupport : ∀ᵐ x ∂exchangeSectorMeasure μ k, u x = 0 ∨ P (x s)) :
    ∀ᵐ z ∂((Measure.pi fun _ : Fin (k s) ↦ μ s).prod (exchangeSectorSpectatorMeasure μ k s)),
      exchangeSectorArmWave μ k s u z = 0 ∨ P z.1 := by
  let hSplit := (measurePreserving_exchangeSectorArmSplit μ k s).symm (exchangeSectorArmSplit k s)
  filter_upwards [exchangeSectorArmWave_ae μ k s u, hSplit.quasiMeasurePreserving.ae hSupport] with z hz hP
  rw [hz]
  exact (exchangeSectorArmSplit_symm_selected k s z) ▸ hP

end
end BoseEinstein
