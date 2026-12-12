import BoseEinstein.ExchangeFillingOccupationArmSplit
import BoseEinstein.ExchangeFillingBoundedColumnWave

/-! The selected occupation-arm wave and its bosonic spectator columns. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private measurePreserving_exchangeSectorPermute from BoseEinstein.ExchangeFillingFockReblockingWave

noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]

set_option maxHeartbeats 1400000 in
/-- A bosonic occupation wave remains bosonic in the selected Cartesian arm
used to form its spectator partial trace. -/
theorem exchangeSectorArmWave_ae_relabel
    (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)] (k : S → ℕ) (s : S)
    (u : exchangeBosonicSector μ k) (σ : Equiv.Perm (Fin (k s))) :
    ∀ᵐ z ∂((Measure.pi fun _ : Fin (k s) ↦ μ s).prod (exchangeSectorSpectatorMeasure μ k s)),
      exchangeSectorArmWave μ k s u.val (z.1 ∘ σ, z.2) = exchangeSectorArmWave μ k s u.val z := by
  let A := Measure.pi fun _ : Fin (k s) ↦ μ s
  let B := exchangeSectorSpectatorMeasure μ k s
  let e := exchangeSectorArmSplit (X := X) k s
  let T (z : (Fin (k s) → X s) × ExchangeSectorSpectators (X := X) k s) := (z.1 ∘ σ, z.2)
  have hT : MeasurePreserving T (A.prod B) (A.prod B) :=
    ((measurePreserving_piCongrLeft (fun _ : Fin (k s) ↦ μ s) σ).symm _).prod (MeasurePreserving.id B)
  let q (j : S) : Equiv.Perm (Fin (k j)) := if hj : j = s then hj.symm ▸ σ else Equiv.refl _
  have hqs : q s = σ := by simp [q]
  have hqj (j : {j : S // j ≠ s}) : q j.val = Equiv.refl _ := dite_eq_right j.property
  have hSplit (x : ExchangeSectorPositions X k) :
      e (fun j i ↦ x j (q j i)) = T (e x) := by
    apply Prod.ext
    · change (fun i ↦ x s (q s i)) = x s ∘ σ
      rw [hqs]
      rfl
    · change (fun (j : {j : S // j ≠ s}) i ↦ x j.val (q j.val i)) = fun (j : {j : S // j ≠ s}) i ↦ x j.val i
      funext j i
      rw [hqj]
      rfl
  have hInv (z : (Fin (k s) → X s) × ExchangeSectorSpectators (X := X) k s) :
      e.symm (T z) = fun j i ↦ e.symm z j (q j i) := by
    apply e.injective
    rw [e.apply_symm_apply, hSplit, e.apply_symm_apply]
  have hU := (mem_exchangeBosonicSector μ k u.val).mp u.property q
  have hBos : ∀ᵐ x ∂exchangeSectorMeasure μ k, u.val (fun j i ↦ x j (q j i)) = u.val x := by
    have h := Lp.coeFn_compMeasurePreserving u.val (measurePreserving_exchangeSectorPermute μ k q)
    change exchangeSectorPermuteL2 μ k q u.val =ᵐ[_] _ at h
    rw [hU] at h
    exact h.symm
  have hE := (measurePreserving_exchangeSectorArmSplit μ k s).symm e
  have hWave := exchangeSectorArmWave_ae μ k s u.val
  filter_upwards [hWave, hT.quasiMeasurePreserving.ae hWave, hE.quasiMeasurePreserving.ae hBos] with z hz hTz hB
  change exchangeSectorArmWave μ k s u.val (T z) = _
  rw [hTz, hz, hInv]
  exact hB

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The finite kinetic diagonal of an actual retained occupation arm supplies
its bounded comparison form-domain objects for all spectator columns. -/
theorem exists_exchangeFillingOccupationAuxiliaryFormColumns
    {L M : SideLength} (k : Option Bool → ℕ) (v : BoundedRepulsion)
    {I J : Type} [Countable I]
    (u : exchangeBosonicSector (exchangeFillingOutputSpeciesVolume L M) k)
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨k (some true), M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2
      (exchangeSectorSpectatorMeasure (exchangeFillingOutputSpeciesVolume L M) k (some true))))
    (hDiag : Summable (fun a : Occupation (k (some true)) ↦ occupationKineticEnergy M a *
      (localExchangeOutputMarginal B (exchangeSectorArmWave (exchangeFillingOutputSpeciesVolume L M) k (some true) u.val)
        (localExchangeRankOne ((occupationBasis ⟨k (some true), M⟩) a).val)).re)) :
    ∃ q : J → hilbertFormDomain ⟨k (some true), M⟩ (.bounded v),
      Summable (fun j ↦ ‖q j‖ ^ 2) ∧ ∀ j,
        (formEmbedding ⟨k (some true), M⟩ (.bounded v) (q j)).val =
          localExchangeOutputColumn (exchangeSectorArmWave (exchangeFillingOutputSpeciesVolume L M) k (some true) u.val)
            (B j) := by
  let b : Box := ⟨k (some true), M⟩
  let μ := exchangeFillingOutputSpeciesVolume L M
  let F := exchangeSectorArmWave μ k (some true) u.val
  refine exists_exchangeFillingBoundedFormColumns b v A B F (fun j ↦ ?_) hDiag
  apply isBosonic_localExchangeOutputColumn
  intro σ
  have h := exchangeSectorArmWave_ae_relabel μ k (some true) u σ
  filter_upwards [h] with z hz
  have hr : relabelConfiguration b σ z.1 = z.1 ∘ σ :=
    funext (relabelConfiguration_apply b σ z.1)
  rw [hr]
  exact hz

end
end BoseEinstein
