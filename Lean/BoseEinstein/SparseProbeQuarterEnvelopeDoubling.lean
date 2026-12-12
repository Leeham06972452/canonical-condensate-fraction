import BoseEinstein.SparseProbeQuarterFieldEnvelope

/-! A sparse majorant for the physical quarter field at its original coupling. -/

namespace BoseEinstein

open Set GoodSiteRouting
open scoped Classical ENNReal Finset

noncomputable section

private theorem sparseTorusGrowth_duplicate {ι : Type*} [Fintype ι] (L : SideLength)
    (z : ι → Torus L) {r K ν : ℝ} {C : ℝ≥0∞} (h : SparseTorusGrowth L z r K C ν) :
    SparseTorusGrowth L (fun i : Fin 2 × ι ↦ z i.2) r K (2 * C) ν := by
  intro x R hLo hHi
  let A := Finset.univ.filter (fun i : ι ↦ torusDistance L x (z i) ≤ R)
  have hP : (Finset.univ.filter (fun i : Fin 2 × ι ↦ torusDistance L x (z i.2) ≤ R)) =
      (Finset.univ : Finset (Fin 2)).product A := by
    ext i
    simp [A]
  rw [hP]
  change (((Finset.univ : Finset (Fin 2)) ×ˢ A).card : ℝ≥0∞) ≤
    2 * C * ENNReal.ofReal ((R / r) ^ ν)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x R hLo hHi) zero_le

private theorem sparseTorusEnvelope_duplicate {ι : Type*} [Fintype ι] (L : SideLength)
    (r : ℝ) (z : ι → Torus L) (x : Torus L) :
    sparseTorusEnvelope L r (fun i : Fin 2 × ι ↦ z i.2) x = 2 * sparseTorusEnvelope L r z x := by
  unfold sparseTorusEnvelope
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin 2, ∑ i, ENNReal.ofReal (Real.exp (-torusDistance L (z i) x / r))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Doubling the center index in the majorant preserves the physical
quarter field and only doubles the sparse counting constant. -/
theorem sparseProbeQuarter_sameCouplingEnvelope (L : SideLength)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε K ν : ℝ} (hε : 0 ≤ ε)
    {C : ℝ≥0∞} (h : SparseTorusGrowth L (fun i : S ↦ torusMeshCenter L i.val) (torusMeshWidth L m) K C ν) :
    let radius := torusMeshWidth L m
    let inner := coldProbeHalfRegion L S (torusMeshCenter L) (radius / 4)
    let z (i : Fin 2 × S) := torusMeshCenter L i.2.val
    SparseTorusGrowth L z radius K (2 * C) ν ∧
      ∀ x, ENNReal.ofReal ((ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x) ≤
        ENNReal.ofReal (ε / radius ^ 2) * sparseTorusEnvelope L radius z x := by
  intro radius inner z
  refine ⟨sparseTorusGrowth_duplicate L (fun i : S ↦ torusMeshCenter L i.val) h, fun x ↦ ?_⟩
  refine (ofReal_coldProbeQuarterField_le_sparseTorusEnvelope L hm S ε hε x).trans ?_
  have hExp : Real.exp (1 / 4) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).trans (by norm_num)
  have hz : sparseTorusEnvelope L radius z x =
      2 * sparseTorusEnvelope L radius (fun i : S ↦ torusMeshCenter L i.val) x :=
    sparseTorusEnvelope_duplicate L radius (fun i : S ↦ torusMeshCenter L i.val) x
  rw [hz, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zero_le
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (div_nonneg hε (sq_nonneg radius))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 * ε) / radius ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp hε) (sq_nonneg radius)
    _ = _ := by ring

end
end BoseEinstein
