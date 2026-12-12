import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic

/-! Exact kinetic reindexing from pure occupation blocks to common Fock probe coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

open private auxiliaryPhysicalOccupationWave_apply_of_other from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "Rest[" t "]" => ({s : S // s ≠ t} → ℕ)

local instance pureProbeOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
private def probeCoordinateEquiv (t : S) :
    GrandOccupation × Rest[t] ≃ (Σ k : S → ℕ, Occupation (k t)) := by
  let e : (ℕ × Rest[t]) ≃ (S → ℕ) :=
    { toFun := fun z ↦ exchangeFillingGradedArmCounts t z.1 z.2
      invFun := fun k ↦ (k t, fun s ↦ k s.val)
      left_inv := fun z ↦ Prod.ext (exchangeFillingGradedArmCounts_self t z.1 z.2)
        (funext (exchangeFillingGradedArmCounts_other t z.1 z.2))
      right_inv := fun k ↦ funext (fun s ↦ by
        by_cases hs : s = t
        · subst s
          exact exchangeFillingGradedArmCounts_self ..
        · exact exchangeFillingGradedArmCounts_other t (k t) (fun s ↦ k s.val) ⟨s, hs⟩) }
  let e₁ : GrandOccupation × Rest[t] ≃ (Σ n : ℕ, Rest[t] × Occupation n) :=
    (Equiv.sigmaProdDistrib Occupation Rest[t]).trans (Equiv.sigmaCongrRight (fun n ↦ Equiv.prodComm (Occupation n) Rest[t]))
  let e₂ : (Σ n : ℕ, Rest[t] × Occupation n) ≃ (Σ z : ℕ × Rest[t], Occupation z.1) :=
    ⟨fun z ↦ ⟨(z.1, z.2.1), z.2.2⟩, fun z ↦ ⟨z.1.1, (z.1.2, z.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₃ : (Σ z : ℕ × Rest[t], Occupation z.1) ≃ (Σ z : ℕ × Rest[t], Occupation (e z t)) :=
    Equiv.sigmaCongrRight (fun z ↦ Equiv.cast (congrArg Occupation (exchangeFillingGradedArmCounts_self t z.1 z.2).symm))
  exact e₁.trans (e₂.trans (e₃.trans (Equiv.sigmaCongrLeft (β := fun k : S → ℕ ↦ Occupation (k t)) e)))

private theorem occupationBasis_val_cast (L' : SideLength) {m n : ℕ} (h : m = n) (a : Occupation n) :
    cast (congrArg (fun i ↦ (ConfigurationL2 ⟨i, L'⟩ : Type)) h.symm) ((occupationBasis ⟨n, L'⟩) a).val =
      ((occupationBasis ⟨m, L'⟩) (cast (congrArg Occupation h.symm) a)).val := by
  subst m
  rfl

private theorem occupationKineticEnergy_cast (L' : SideLength) {m n : ℕ} (h : m = n) (a : Occupation n) :
    occupationKineticEnergy L' (cast (congrArg Occupation h.symm) a) = occupationKineticEnergy L' a := by
  subst m
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A pure native selected arm's exact kinetic diagonals on its occupation
blocks sum to its kinetic mean on the common number-resolved Fock probes. -/
theorem hasSum_purePhysicalOccupation_grandKinetic (N : ℕ)
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ) (t : S) :
    let ψ := auxiliaryPhysicalOccupationWave N W
    let Occ := ExchangeOccupations S (Fintype.card (Fin N))
    ∀ (E : Occ → ℝ),
      (∀ k : Occ, HasSum (fun a : Occupation (k.val t) ↦ occupationKineticEnergy (side t) a *
        (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t)
          (exchangeSectorArmWave η k.val t (ψ k.val))
          (localExchangeRankOne ((occupationBasis ⟨k.val t, side t⟩) a).val)).re) (E k)) →
    HasSum (fun x : GrandOccupation ↦ occupationKineticEnergy (side t) x.2 *
      ∑' d : Rest[t], exchangeFillingGradedArmProbe η t ψ x.1 ((occupationBasis ⟨x.1, side t⟩) x.2).val d) (∑ k : Occ, E k) := by
  intro ψ Occ E hE
  let T (k : S → ℕ) (a : Occupation (k t)) : ℝ := occupationKineticEnergy (side t) a *
    exchangeFillingOccupationArmProbe η t ψ k ((occupationBasis ⟨k t, side t⟩) a).val
  have hT₀ (k : S → ℕ) (a : Occupation (k t)) : 0 ≤ T k a :=
    mul_nonneg (occupationKineticEnergy_nonneg _ _) (sq_nonneg _)
  have hRow (k : Occ) : HasSum (T k.val) (E k) := by
    refine (hE k).congr_fun ?_
    intro a
    let x := ((occupationBasis ⟨k.val t, side t⟩) a).val
    let f := exchangeSectorArmWave η k.val t (ψ k.val)
    have he := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis
      (volume : Measure (Configuration ⟨k.val t, side t⟩))) (manyChartPhysicalSpectatorBasis k.val t) x f
    exact congrArg (occupationKineticEnergy (side t) a * ·) he.symm
  have hZero (k : S → ℕ) (hk : (∑ s, k s) ≠ Fintype.card (Fin N)) : T k = 0 := by
    have h := auxiliaryPhysicalOccupationWave_apply_of_other N W k (by simpa only [Fintype.card_fin] using hk)
    funext a
    change occupationKineticEnergy (side t) a * ‖partialInnerProductL ((occupationBasis ⟨k t, side t⟩) a).val
      (exchangeSectorArmWave η k t (ψ k))‖ ^ 2 = 0
    rw [h, map_zero, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hRows (k : S → ℕ) : Summable (T k) := by
    by_cases hk : (∑ s, k s) = Fintype.card (Fin N)
    · exact (hRow ⟨k, hk⟩).summable
    · rw [hZero k hk]
      exact summable_zero
  let A (k : S → ℕ) := ∑' a, T k a
  have hAS : HasSum A (∑ k : Occ, E k) := by
    let U : Set (S → ℕ) := {k | (∑ s, k s) = Fintype.card (Fin N)}
    have hFit : U.indicator A = A := by
      funext k
      by_cases hk : k ∈ U
      · exact indicator_of_mem hk _
      · rw [indicator_of_notMem hk, show A k = 0 by simp only [A, hZero k hk, Pi.zero_apply, tsum_zero]]
    have hTS : (∑' k : Occ, A k.val) = ∑ k : Occ, E k := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl (fun k _ ↦ (hRow k).tsum_eq)
    have hU : U.Finite := by
      change Finite Occ
      infer_instance
    have hA : Summable A := summable_of_hasFiniteSupport (hU.subset (fun k hk ↦ by
      by_contra hn
      exact hk (by simp only [A, hZero k hn, Pi.zero_apply, tsum_zero])))
    exact ((tsum_subtype U A).trans (congrArg tsum hFit)).symm.trans hTS ▸ hA.hasSum
  let f (z : Σ k : S → ℕ, Occupation (k t)) := T z.1 z.2
  have hf : HasSum f (∑ k : Occ, E k) := hasSum_sigma_of_nonneg_rows (fun z ↦ hT₀ z.1 z.2)
    (fun k ↦ (hRows k).hasSum) hAS
  let g (z : GrandOccupation × Rest[t]) := f (probeCoordinateEquiv t z)
  have hG : HasSum g (∑ k : Occ, E k) := (probeCoordinateEquiv t).hasSum_iff.mpr hf
  have hTerm (a : GrandOccupation) (d : Rest[t]) : g (a, d) = occupationKineticEnergy (side t) a.2 *
      exchangeFillingGradedArmProbe η t ψ a.1 ((occupationBasis ⟨a.1, side t⟩) a.2).val d := by
    rcases a with ⟨n, a⟩
    let k := exchangeFillingGradedArmCounts t n d
    let hk : k t = n := exchangeFillingGradedArmCounts_self t n d
    let a' := cast (congrArg Occupation hk.symm) a
    change T k a' = _
    unfold T exchangeFillingGradedArmProbe
    rw [occupationBasis_val_cast (side t) hk a]
    exact congrArg (· * _) (occupationKineticEnergy_cast (side t) hk a)
  refine (hG.prod_fiberwise (fun a ↦ (hG.summable.prod_factor a).hasSum)).congr_fun ?_
  intro a
  rw [tsum_congr (hTerm a), tsum_mul_left]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

