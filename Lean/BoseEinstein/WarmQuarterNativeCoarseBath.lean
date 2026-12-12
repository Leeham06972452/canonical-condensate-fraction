import BoseEinstein.WarmQuarterBalancedBathLayout
import BoseEinstein.WarmQuarterOrderedPhysicalBath

/-! The native geometry provides the reference and field-cost inputs. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Topology

noncomputable section

/-- Coarse mass on one healing mesh for each exact repulsive probe field. -/
def WarmRoundedQuarterCoarseOccupancy (gain mass : ℝ) (b : Box) (v : Interaction)
    (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∃ grid : ℕ, 0 < grid ∧ K ≤ torusMeshWidth b.side grid ∧ torusMeshWidth b.side grid ≤ 2 * K ∧
    WarmQuarterCoarseMass b v T S gain μ v.scatteringLength mass grid

set_option maxHeartbeats 1800000 in
/-- The exact balanced witness supplies the separated reference centers, the
fine-site enumeration, and the field cost needed in the physical bath proof. -/
theorem warmQuarterCoarseBathInputs_of_balanced
    (b : Box) (v : Interaction) (τ : Temperature) {m n N base : ℕ}
    (hMesh : m = n * N) (hn : 0 < n) (hN : 0 < N) (hBase : 0 < base) {K μ gain mass β₀ ζ : ℝ}
    (hK : 1 ≤ K) (hGain : 0 ≤ gain) (hβ₀ : 0 < β₀) (hβ : β₀ ≤ τ.val⁻¹) (hζ : ζ ≤ 1)
    (hDensity : b.density ≤ 2)
    (hHlo : 4 * K ≤ torusMeshWidth b.side n)
    (hHhi : torusMeshWidth b.side n ≤ (base : ℝ) * (4 * K))
    (hFine : torusMeshWidth b.side m ≤ K)
    (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < m)
    (hMass : WarmRoundedQuarterCoarseOccupancy gain mass b v τ K μ (subperiodWitnessSites V hValid)) :
    WarmRoundedQuarterCoarseBathInputs gain mass
      (gain * 2 * ((base : ℝ) ^ 3 * 216) / 64 + β₀⁻¹) (4 * (base : ℝ) + 1)
      b v τ K μ (subperiodWitnessSites V hValid) := by
  classical
  subst m
  let r := torusMeshWidth b.side (n * N)
  let H := torusMeshWidth b.side n
  let R := 4 * K / r
  let S := subperiodWitnessSites V hValid
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr (Nat.mul_pos hn hN))
  have hH : H = r * N := by
    dsimp only [H, r, torusMeshWidth]
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne', show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
  have hR : 1 ≤ R := by
    apply (le_div_iff₀ hr).mpr
    simp only [one_mul]
    linarith only [hFine, hK₀]
  have hSize : (N : ℝ) ≤ (base : ℝ) * R := by
    dsimp only [R]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).mpr
    rwa [mul_comm (N : ℝ) r, ← hH]
  obtain ⟨C, hC, fiber, e, hSep, hParent, hFiber⟩ :=
    exists_warmQuarterBalancedBathLayout b.side hn hN V hV hValid
  let c : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let e' : Fin fiber × Fin C.card ≃ S := ((Equiv.refl _).prodCongr c).trans e
  obtain ⟨grid, hGrid, hWidth, hWidth', hOccupancy⟩ := hMass
  refine ⟨grid, C.card, fiber, hGrid, hWidth, hWidth', fun i ↦ torusMeshCenter b.side (c i).val,
    e', ?_, ?_, ?_, hOccupancy⟩
  · intro i j hij
    have h := hSep (fun he ↦ hij (c.injective he))
    change 30 * H ≤ _ at h
    have h' : 2 * torusMeshWidth b.side grid < 30 * H := by
      linarith only [hWidth', hHlo, hK₀]
    exact h'.trans_le h
  · intro q i
    have h := sparseField_torusMeshCell_dist_center_le b.side hn (c i).val (hParent q (c i))
    change torusDistance b.side _ _ ≤ H at h
    exact h.trans (by nlinarith only [hHhi, hFine, hK₀])
  · have hCount : (S.card : ℝ) = (C.card : ℝ) * (fiber : ℝ) := by
      have h := Fintype.card_congr e
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h
      exact_mod_cast h.symm.trans (Nat.mul_comm fiber C.card)
    have hFib := warmQuarter_balancedFiber_card_le hN hBase V hV hR hSize hC.choose
    rw [hFiber ⟨hC.choose, hC.choose_spec⟩] at hFib
    have hPow : R ^ ζ ≤ R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hζ
    have hCardR : (S.card : ℝ) ≤ (C.card : ℝ) * ((base : ℝ) ^ 3 * 54) * R := by
      rw [hCount]
      have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ (base : ℝ) ^ 3 * 54 by positivity)
      have h' : (fiber : ℝ) ≤ ((base : ℝ) ^ 3 * 54) * R := hFib.trans (by simpa only [mul_assoc] using h)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg C.card)
    have hSites : (S.card : ℝ) * r ≤ (C.card : ℝ) * ((base : ℝ) ^ 3 * 216) * K := by
      refine (mul_le_mul_of_nonneg_right hCardR hr.le).trans_eq ?_
      dsimp only [R]
      field_simp [hr.ne']
      ring
    have hCost : gain * b.density * (S.card : ℝ) * r / 64 ≤
        (gain * 2 * ((base : ℝ) ^ 3 * 216) / 64) * ((C.card : ℝ) * K) := by
      have h := mul_le_mul hDensity hSites (by positivity : 0 ≤ (S.card : ℝ) * r) (by norm_num : (0 : ℝ) ≤ 2)
      convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hGain) (by norm_num : (0 : ℝ) ≤ 64) using 1 <;> ring
    have hT : τ.val ≤ β₀⁻¹ := by simpa only [inv_inv] using inv_anti₀ hβ₀ hβ
    have hC₁ : (1 : ℝ) ≤ C.card := by exact_mod_cast hC.card_pos
    have hEnt : τ.val * Real.exp (-1) ≤ β₀⁻¹ * ((C.card : ℝ) * K) :=
      (mul_le_of_le_one_right τ.property.le (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (hT.trans (le_mul_of_one_le_right (inv_nonneg.mpr hβ₀.le) (one_le_mul_of_one_le_of_one_le hC₁ hK)))
    exact (add_le_add hCost hEnt).trans_eq (by ring)

set_option maxHeartbeats 1900000 in
/-- On native rounded witnesses, the physical coarse occupancy and the
retained long quota give the original canonical long-occupation lower tail. -/
theorem exists_eventually_roundedWarmQuarterLongOccupationTail_of_occupancyAndRetained
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm quota mass : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hQuota : 0 < quota) (hMass : 0 ≤ mass)
    (hOccupancy : EventuallyColdRoundedWitnesses v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass))
    (hRetained : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S)) :
    ∃ rate > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦ WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := half_pos hβ
  let energy := gain * 2 * ((base : ℝ) ^ 3 * 216) / 64 + β₀⁻¹
  have hEnergy : 0 ≤ energy := by dsimp only [energy]; positivity
  refine exists_eventually_roundedWarmQuarterLongOccupationTail_of_coarseAndRetained
    v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase (reach := 4 * (base : ℝ) + 1)
    hζ hGain hArm hArmHi hQuota hMass hEnergy ?_ hRetained
  obtain ⟨hNative, _⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  unfold EventuallyColdRoundedWitnesses at hOccupancy ⊢
  filter_upwards [hOccupancy] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt (half_lt_self hβ),
    hHealing.eventually_ge_atTop (1 : ℝ), hHealing.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiOccupancy hiβ hiHealing hiScale
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hiOccupancy, hDensity] with box hbOccupancy hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH : torusMeshWidth b.side n = mesh.coarseSide := by
    change b.side.val / ((base ^ mesh.coarseLevel : ℕ) : ℝ) = mesh.coarseSide
    apply (div_eq_iff (by exact_mod_cast (pow_pos hBase mesh.coarseLevel).ne')).mpr
    rw [mul_comm, Nat.cast_pow]
    exact mesh.coarse_tiling
  have hFine : torusMeshWidth b.side m ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  exact warmQuarterCoarseBathInputs_of_balanced b w τ hMesh (pow_pos hBase _) (pow_pos hBase _) hBase
    hiHealing hGain.le hβ₀ hiβ.le hζ.le (show b.density ≤ 2 from hbDensity.le)
    (hH.symm ▸ mesh.coarseSide_mem.1) (hH.symm ▸ mesh.coarseSide_mem.2.le) hFine
    V hV hValid (hbOccupancy mesh V hV hValid)

end
end BoseEinstein
