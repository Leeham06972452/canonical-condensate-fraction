import BoseEinstein.HardSphereManyVacancies
import BoseEinstein.HardSphereForwardSecants
import BoseEinstein.VacancyFewOccupied
import BoseEinstein.ConfinedVacancyWeightBounds

/-!
# Both isolated-site counts are extensive under the bulk free-energy limit
-/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 2800000 in
/-- Given the convex bulk free-energy limit, both site counts exceed
positive fractions of the volume with arbitrarily high probability.
The occupied-site estimate uses insertions over a fixed density span. -/
theorem eventually_many_hardSphere_vacant_and_occupied_sites
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d θ : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ b : Box in thermodynamic d,
      ∃ n : ℕ, 0 < n ∧ 10 * a.val ≤ torusMeshWidth b.side n ∧ torusMeshWidth b.side n ≤ 20 * a.val ∧
        let z : (Fin 3 → Fin n) → Torus b.side := torusMeshCenter b.side
        let s := T.val⁻¹ / 2
        (canonicalLoopMeasure b (.hardSphere a) T).real
          {p | ((vacantSites b s (2 * a.val) z p).card : ℝ) < γ * b.volume ∨
            ((occupiedVacancySites b a.val s z p).card : ℝ) < γ * b.volume} < θ := by
  classical
  have hD : 0 < D := hd.1.trans hd.2
  obtain ⟨α, L₀, hα, hGrid⟩ := exists_uniform_many_hardSphere_vacantSites a T hD hDilute
    (div_pos hθ (by norm_num) : 0 < θ / 2)
  obtain ⟨C, τ, _, hτ, hSec⟩ := exists_eventually_hardSphere_log_partitionRatio_add_floor_le
    a T hd hDilute hf hLim
  obtain ⟨w₀, _, hw₀, _, hW⟩ := exists_uniform_confinedVacancyWeight_bounds a T
  let l := Real.exp (C + 1)
  have hl : 0 < l := Real.exp_pos _
  let t := min (D - d) (min τ (min (α / 2) (w₀ * α / (4 * l)))) / 2
  have hT₀ : 0 < min (D - d) (min τ (min (α / 2) (w₀ * α / (4 * l)))) :=
    lt_min (sub_pos.mpr hd.2) (lt_min hτ (lt_min (by positivity) (by positivity)))
  have ht : 0 < t := div_pos hT₀ (by norm_num)
  have htMin : t < min (D - d) (min τ (min (α / 2) (w₀ * α / (4 * l)))) := by
    dsimp only [t]
    linarith
  have htD : d + t < D := by
    have h := htMin.trans_le (min_le_left (D - d) _)
    linarith
  have htτ : t < τ := htMin.trans_le ((min_le_right (D - d) _).trans (min_le_left τ _))
  have htα : t ≤ α / 2 := htMin.le.trans
    ((min_le_right (D - d) _).trans ((min_le_right τ _).trans (min_le_left _ _)))
  have htl : 4 * l * t ≤ w₀ * α := by
    have hh : t ≤ w₀ * α / (4 * l) := htMin.le.trans
      ((min_le_right (D - d) _).trans ((min_le_right τ _).trans (min_le_right _ _)))
    have hm := (le_div_iff₀ (show 0 < 4 * l by positivity)).mp hh
    nlinarith only [hm]
  let γ := min α t
  refine ⟨γ, lt_min hα ht, ?_⟩
  let k (b : Box) := ⌊t * b.volume⌋₊
  have hVol : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  have hkTop : Tendsto (fun b : Box ↦ (k b : ℝ)) (thermodynamic d) atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [(tendsto_atTop.1 hVol) ((M + 1) / t)] with b hb
    have h := (div_le_iff₀ ht).mp hb
    have h' := Nat.lt_floor_add_one (t * b.volume)
    dsimp only [k]
    linarith
  have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hkTop
  filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic d)) (max L₀ (max 1 (20 * a.val))),
    (tendsto_order.1 (tendsto_density_thermodynamic d)).2 D hd.2,
    hSec t ⟨ht, htτ⟩, eventually_hardSphere_partitionFunction_pos_through_add_floor a T ht.le htD hDilute,
    (tendsto_order.1 hExp).2 (θ / 2) (by positivity)] with b hb hDensity hLog hZ hExpSmall
  have hL₀ : L₀ ≤ b.side.val := (le_max_left _ _).trans hb
  have hL₁ : 1 ≤ b.side.val := ((le_max_left _ _).trans (le_max_right L₀ _)).trans hb
  have hLa : 20 * a.val ≤ b.side.val := ((le_max_right _ _).trans (le_max_right L₀ _)).trans hb
  have hN : (b.particles : ℝ) ≤ D * b.volume := (div_le_iff₀ b.volume_pos).mp hDensity.le
  obtain ⟨n, hn, hLo, hHi, hVac⟩ := hGrid b.side hL₀
  refine ⟨n, hn, hLo, hHi, ?_⟩
  let I := Fin 3 → Fin n
  let z : I → Torus b.side := torusMeshCenter b.side
  let s := T.val⁻¹ / 2
  let U (p : CanonicalLoopSample b) := ((vacantSites b s (2 * a.val) z p).card : ℝ)
  let J (p : CanonicalLoopSample b) := ((occupiedVacancySites b a.val s z p).card : ℝ)
  let F := {p | U p < α * b.volume}
  let G := {p | α * b.volume ≤ U p ∧ J p ≤ t * b.volume}
  let μ := canonicalLoopMeasure b (.hardSphere a) T
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  have hZ₀ : 0 < interactionPartitionFunction b (.hardSphere a) T := by
    simpa only [Nat.add_zero, hSelf] using hZ 0 (Nat.zero_le _)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ₀
  have hV : μ.real F < θ / 2 := by
    have h : μ.real {p | (vacantSiteCount b s (2 * a.val) z p).toReal < α * b.volume} < θ / 2 :=
      hVac b.particles hN
    simpa only [F, U, vacantSiteCount_eq_card_vacantSites, ENNReal.toReal_natCast] using h
  have hSep (i j : I) (hij : i ≠ j) : 10 * a.val ≤ torusDistance b.side (z i) (z j) :=
    hLo.trans (torusMeshWidth_le_dist_centers b.side hn hij)
  have hw : w₀ ≤ confinedVacancyWeight b a T := (hW b hL₁ hLa).1
  have hk : (k b : ℝ) ≤ t * b.volume := Nat.floor_le (mul_nonneg ht.le b.volume_pos.le)
  have hkα : (k b : ℝ) ≤ (α / 2) * b.volume := hk.trans (mul_le_mul_of_nonneg_right htα b.volume_pos.le)
  have hαV : (k b : ℝ) ≤ α * b.volume := by linarith [mul_nonneg hα.le b.volume_pos.le]
  have hGain : l * (t * b.volume + (k b : ℝ)) ≤ confinedVacancyWeight b a T * (α * b.volume - k b) := calc
    _ ≤ l * (2 * t * b.volume) := mul_le_mul_of_nonneg_left (by linarith) hl.le
    _ = (4 * l * t) * (b.volume / 2) := by ring
    _ ≤ (w₀ * α) * (b.volume / 2) := mul_le_mul_of_nonneg_right htl (div_nonneg b.volume_pos.le (by norm_num))
    _ = w₀ * ((α / 2) * b.volume) := by ring
    _ ≤ w₀ * (α * b.volume - k b) := mul_le_mul_of_nonneg_left (by linarith) hw₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hαV)
  let R := interactionPartitionFunction (b.withParticles (b.particles + k b)) (.hardSphere a) T /
    interactionPartitionFunction b (.hardSphere a) T
  have hMul : l ^ k b * μ.real G ≤ R :=
    hardSphere_lowOccupied_probability_mul_pow_le b a T b.particles z hSep (hw₀.trans_le hw)
      (k b) hZ hl.le hαV hGain
  have hR : R ≤ Real.exp (C * k b) := by
    have hPos : 0 < R := div_pos (hZ (k b) le_rfl) hZ₀
    rw [← Real.exp_log hPos, Real.exp_le_exp]
    exact hLog
  have hPower : Real.exp (-(k b : ℝ)) * l ^ k b = Real.exp (C * k b) := by
    rw [show l ^ k b = Real.exp ((k b : ℝ) * (C + 1)) from (Real.exp_nat_mul (C + 1) (k b)).symm, ← Real.exp_add]
    congr 1
    ring
  have hG : μ.real G < θ / 2 := by
    have hM := hMul.trans (hR.trans_eq hPower.symm)
    have hM' : μ.real G * l ^ k b ≤ Real.exp (-(k b : ℝ)) * l ^ k b := by
      rwa [mul_comm (μ.real G)]
    exact ((mul_le_mul_iff_of_pos_right (pow_pos hl _)).mp hM').trans_lt hExpSmall
  have hSub : {p | U p < γ * b.volume ∨ J p < γ * b.volume} ⊆ F ∪ G := by
    intro p hp
    by_cases h : U p < α * b.volume
    · exact Or.inl h
    · right
      refine ⟨le_of_not_gt h, ?_⟩
      have hJ := hp.resolve_left (fun hu ↦ h (hu.trans_le
        (mul_le_mul_of_nonneg_right (min_le_left α t) b.volume_pos.le)))
      exact hJ.le.trans (mul_le_mul_of_nonneg_right (min_le_right α t) b.volume_pos.le)
  change μ.real {p | U p < γ * b.volume ∨ J p < γ * b.volume} < θ
  exact (measureReal_mono hSub).trans_lt ((measureReal_union_le F G).trans_lt (by linarith))

end
end BoseEinstein
