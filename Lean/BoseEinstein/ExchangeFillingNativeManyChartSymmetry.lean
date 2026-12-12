import BoseEinstein.ExchangeFillingNativeManyChartSpecies
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable
import BoseEinstein.ExchangeFillingNativeSymmetryWave

/-! The simultaneous physical exchange preserves exact labelled bosonic symmetry. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private rotateLabel_eq_sum from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private exchangeScreenAssignmentAmplitude_relabel from BoseEinstein.ExchangeFillingNativeSymmetryWave

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

private theorem rotateLabel_relabel {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (a : ι)
    (U : (ι → Point) → ℂ) (z : ι → Point) :
    F.rotateLabel a U (z ∘ σ) = F.rotateLabel (σ a) (fun w ↦ U (w ∘ σ)) z := by
  simp only [rotateLabel_eq_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  funext b
  by_cases hb : b = a
  · subst b
    simp
  · simp [Function.update_of_ne hb, Function.update_of_ne (fun h ↦ hb (σ.injective h))]

private theorem rotate_relabel {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (order : List ι)
    (U : (ι → Point) → ℂ) (z : ι → Point) :
    F.rotate order U (z ∘ σ) = F.rotate (order.map σ) (fun w ↦ U (w ∘ σ)) z := by
  induction order generalizing z with
  | nil => rfl
  | cons a order ih =>
    simp only [rotate, List.foldr_cons, List.map_cons] at ih ⊢
    rw [F.rotateLabel_relabel]
    exact congrArg (fun V ↦ F.rotateLabel (σ a) V z) (funext ih)

omit [Fintype C] in
/-- The real screening angles are equivariant under every label permutation. -/
theorem upperScreenAngle_relabel {ι : Type*} [Fintype ι] [DecidableEq ι] (K r : ℝ)
    (σ : Equiv.Perm ι) (x : ι → InputPoint) (a : ι) : F.upperScreenAngle K r a (x ∘ σ) =
      F.upperScreenAngle K r (σ a) x := by
  simp only [upperScreenAngle, Function.comp_apply]
  split
  · rfl
  · unfold exchangeScreenAngle
    congr 2
    exact Fintype.prod_equiv σ _ _ (fun i ↦ by simp [σ.apply_eq_iff_eq])

variable {m : ℕ}

local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ

/-- The complete actual joint wave preserves pointwise permutation symmetry. -/
theorem jointValue_relabel (θ : Θ)
    (hθ : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (U : (Fin (m + 1) → InputPoint) → ℂ)
    (hU : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x)
    (σ : Equiv.Perm (Fin (m + 1))) (z : Fin (m + 1) → Point) :
    F.jointValue θ U (z ∘ σ) = F.jointValue θ U z := by
  let order := List.finRange (m + 1)
  have hOrder : (order.map σ).Perm order := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective) (List.nodup_finRange _)).mpr
    intro i
    exact ⟨fun _ ↦ List.mem_finRange i,
      fun _ ↦ List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, σ.apply_symm_apply i⟩⟩
  have hRoute : (fun w ↦ routingValue θ U (w ∘ σ)) = routingValue θ U := by
    funext w
    let x (a : Fin (m + 1)) := forgetRoute (w a)
    let d (a : Fin (m + 1)) := readRoute (w a)
    change (exchangeScreenAssignmentAmplitude (fun a ↦ θ a (x ∘ σ)) (d ∘ σ) : ℂ) * U (x ∘ σ) = _
    rw [show (fun a ↦ θ a (x ∘ σ)) = (fun a ↦ θ a x) ∘ σ from funext fun a ↦ hθ σ x a,
      exchangeScreenAssignmentAmplitude_relabel, hU]
    rfl
  change F.rotate order (routingValue θ U) (z ∘ σ) = F.rotate order (routingValue θ U) z
  rw [F.rotate_relabel, hRoute, F.rotate_eq_of_perm hOrder]

variable [MeasurableSpace C] [MeasurableSingletonClass C]

local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)

/-- The actual upper exchange isometry of a bosonic native input is bosonic. -/
theorem jointIsometry_preserves_symmetry (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 ν) (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x) :
    ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ᵐ z ∂μ,
      F.jointIsometry θ hθ hPhysical u (z ∘ σ) = F.jointIsometry θ hθ hPhysical u z := by
  intro σ
  have hIso := F.jointIsometry_ae θ hθ hPhysical u U hU hRep
  have hπ : MeasurePreserving (fun z : Fin (m + 1) → Point ↦ z ∘ σ) μ μ :=
    (measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ pointVolume C L M) σ).symm _
  filter_upwards [hIso, hπ.quasiMeasurePreserving.ae hIso] with z hz hσ
  exact hσ.trans ((F.jointValue_relabel θ hEqv U hSym σ z).trans hz.symm)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
