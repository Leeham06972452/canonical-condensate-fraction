import BoseEinstein.ExchangeFillingManyChartPhysicalSectorSupport
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic
import BoseEinstein.FockHusimiSpectralCost

/-! Number-sector mass of the same measured bosonic rank-one probes. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace
noncomputable section

open private hasSum_prod_of_nonneg_rows from BoseEinstein.FockHusimiSpectralCost
open private basis_hasSum_norm_sq from BoseEinstein.LocalExchangeOutputMarginal

variable {S : Type} [Fintype S] (L : S → SideLength)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (L t)))
local notation "B[" n "," t "]" => Box.mk n (L t)
local notation "Rest[" t "]" => ({s : S // s ≠ t} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- Summing the exact physical rank-one tests over the occupation basis
recovers the full norm of the actual bosonic occupation block. -/
theorem hasSum_exchangeFillingOccupationArmProbe_mass {J : Type} (t : S) (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (hψ : ψ k ∈ exchangeBosonicSector η k)
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k t))) :
    HasSum (fun i : Occupation (k t) ↦ exchangeFillingOccupationArmProbe η t ψ k ((occupationBasis B[k t,t]) i).val)
      (‖ψ k‖ ^ 2) := by
  let b := B[k t,t]
  let f := exchangeSectorArmWave η k t (ψ k)
  let g (j : J) := localExchangeOutputColumn f (B j)
  have hSym (j : J) : IsBosonic b (g j) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    have h := exchangeSectorArmWave_ae_relabel η k t ⟨ψ k, hψ⟩ σ
    filter_upwards [h] with z hz
    rw [show relabelConfiguration b σ z.1 = z.1 ∘ σ from funext (relabelConfiguration_apply b σ z.1)]
    exact hz
  let u (j : J) : BosonicL2 b := ⟨g j, (mem_bosonicSubmodule b _).2 (hSym j)⟩
  let _ : CompleteSpace (BosonicL2 b) := (isClosed_bosonicSubmodule b).isComplete.completeSpace_coe
  let q (j : J) (i : Occupation b.particles) := ‖⟪((occupationBasis b) i).val, g j⟫_ℂ‖ ^ 2
  have hRow (j : J) : HasSum (q j) (‖g j‖ ^ 2) := by
    have h := basis_hasSum_norm_sq (occupationBasis b) (u j)
    exact h
  have hG : HasSum (fun j ↦ ‖g j‖ ^ 2) (‖ψ k‖ ^ 2) :=
    ((exchangeSectorArmWave η k t).norm_map (ψ k)) ▸
      hasSum_localExchangeOutputColumn_norm_sq (configurationFourierBasis b) B f
  have hQ : HasSum (fun z : J × Occupation b.particles ↦ q z.1 z.2) (‖ψ k‖ ^ 2) :=
    hasSum_prod_of_nonneg_rows (fun _ ↦ sq_nonneg _) hRow hG
  have hSwap := (Equiv.prodComm (Occupation b.particles) J).hasSum_iff.mpr hQ
  exact hSwap.prod_fiberwise (fun i ↦ hasSum_localExchangeOutputColumn_probe B f ((occupationBasis b) i).val)

set_option maxHeartbeats 1100000 in
/-- The same mass identity expressed with the selected and spectator
particle counts used in the actual Fock probe. -/
theorem hasSum_exchangeFillingGradedArmProbe_mass {J : Type} (t : S) (ψ : ExchangeFillingOccupationAmbient η)
    (n : ℕ) (d : Rest[t]) (hψ : ψ (exchangeFillingGradedArmCounts t n d) ∈ exchangeBosonicSector η (exchangeFillingGradedArmCounts t n d))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η (exchangeFillingGradedArmCounts t n d) t))) :
    HasSum (fun i : Occupation n ↦ exchangeFillingGradedArmProbe η t ψ n ((occupationBasis B[n,t]) i).val d)
      (‖ψ (exchangeFillingGradedArmCounts t n d)‖ ^ 2) := by
  let k := exchangeFillingGradedArmCounts t n d
  have hn : k t = n := exchangeFillingGradedArmCounts_self t n d
  have h (m : ℕ) (hm : k t = m) : HasSum (fun i : Occupation m ↦ exchangeFillingOccupationArmProbe η t ψ k
      (cast (congrArg (fun v : ℕ ↦ (ConfigurationL2 B[v,t] : Type _)) hm.symm) ((occupationBasis B[m,t]) i).val))
      (‖ψ k‖ ^ 2) := by
    subst m
    exact (hasSum_exchangeFillingOccupationArmProbe_mass L t ψ k hψ B).congr_fun (fun i ↦ by rfl)
  exact h n hn

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
