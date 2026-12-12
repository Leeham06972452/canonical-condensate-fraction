import BoseEinstein.HardSphereManyVacantOccupied
import BoseEinstein.HardSphereVacancyTiltTails

/-!
# The gain band and differentiability of the convex bulk limit
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem eventually_hardSphere_partitionFunction_pos_at_density
    (a : {a : ℝ // 0 < a}) (T : Temperature) {d D : ℝ} (hd : d < D)
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∀ᶠ b in thermodynamic d, 0 < interactionPartitionFunction b (.hardSphere a) T := by
  filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic d)) (20 * a.val),
    (tendsto_order.1 (tendsto_density_thermodynamic d)).2 D hd] with b hL hD
  exact hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hL ((div_le_iff₀ b.volume_pos).mp hD.le)

set_option maxHeartbeats 1750000 in
/-- Almost all mass lies in the extensive count classes whose gain is
between the one-sided derivative thresholds, up to the given tolerance. -/
theorem eventually_hardSphere_vacancyLogGain_band_mass
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d η θ : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    (hη : 0 < η) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    let xL := -(derivWithin f (Iio d) d) / T.val
    let xR := -(derivWithin f (Ioi d) d) / T.val
    ∃ γ > 0, ∀ᶠ b : Box in thermodynamic d,
      ∃ n : ℕ, 0 < n ∧ 10 * a.val ≤ torusMeshWidth b.side n ∧ torusMeshWidth b.side n ≤ 20 * a.val ∧
        let z : (Fin 3 → Fin n) → Torus b.side := torusMeshCenter b.side
        let μ := canonicalLoopMeasure b (.hardSphere a) T
        let e := γ * b.volume
        let w := confinedVacancyWeight b a T
        1 - θ ≤ μ.real {p |
          let q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z p
          e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧
            xL - η < vacancyLogGain w q ∧ vacancyLogGain w q < xR + η} := by
  classical
  intro xL xR
  have hθ₀ : 0 < θ / 3 := div_pos hθ (by norm_num)
  obtain ⟨γ, hγ, hMany⟩ := eventually_many_hardSphere_vacant_and_occupied_sites a T hd hDilute hθ₀ hf hLim
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hMany, eventually_hardSphere_vacancyLogGain_tails_small a T hd hDilute hγ hη hθ₀ hf hLim,
    eventually_hardSphere_partitionFunction_pos_at_density a T hd.2 hDilute] with b hM hT hZ
  obtain ⟨n, hn, hLo, hHi, hBad⟩ := hM
  refine ⟨n, hn, hLo, hHi, ?_⟩
  intro z μ e w
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let Q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z
  let X (p : CanonicalLoopSample b) := vacancyLogGain w (Q p)
  let E := {p | e ≤ ((Q p).1 : ℝ) ∧ e ≤ ((Q p).2 : ℝ) ∧ xL - η < X p ∧ X p < xR + η}
  let F := {p | ((Q p).1 : ℝ) < e ∨ ((Q p).2 : ℝ) < e}
  let G := {p | e ≤ ((Q p).1 : ℝ) ∧ e ≤ ((Q p).2 : ℝ) ∧ xR + η ≤ X p}
  let H := {p | e ≤ ((Q p).1 : ℝ) ∧ e ≤ ((Q p).2 : ℝ) ∧ X p ≤ xL - η}
  have hSep (i j : Fin 3 → Fin n) (hij : i ≠ j) :
      10 * a.val ≤ torusDistance b.side (z i) (z j) :=
    hLo.trans (torusMeshWidth_le_dist_centers b.side hn hij)
  have hF : μ.real F < θ / 3 := hBad
  have hGH : μ.real G < θ / 3 ∧ μ.real H < θ / 3 :=
    hT (Fin 3 → Fin n) z hSep
  have hCover : (univ : Set (CanonicalLoopSample b)) ⊆ E ∪ (F ∪ (G ∪ H)) := by
    intro p _
    by_cases hF : p ∈ F
    · exact Or.inr (Or.inl hF)
    have hU : e ≤ ((Q p).1 : ℝ) := le_of_not_gt (fun h ↦ hF (Or.inl h))
    have hJ : e ≤ ((Q p).2 : ℝ) := le_of_not_gt (fun h ↦ hF (Or.inr h))
    by_cases hG : xR + η ≤ X p
    · exact Or.inr (Or.inr (Or.inl ⟨hU, hJ, hG⟩))
    by_cases hH : X p ≤ xL - η
    · exact Or.inr (Or.inr (Or.inr ⟨hU, hJ, hH⟩))
    exact Or.inl ⟨hU, hJ, lt_of_not_ge hH, lt_of_not_ge hG⟩
  have hCoverM := measureReal_mono (μ := μ) hCover
  rw [probReal_univ] at hCoverM
  have hTail := (measureReal_union_le (μ := μ) F (G ∪ H)).trans
    (add_le_add le_rfl (measureReal_union_le G H))
  have hAll := hCoverM.trans ((measureReal_union_le E (F ∪ (G ∪ H))).trans (add_le_add le_rfl hTail))
  change 1 - θ ≤ μ.real E
  linarith [hGH.1, hGH.2]

set_option maxHeartbeats 1450000 in
/-- The two one-sided derivatives agree at every interior dilute
density at which the convex bulk free-energy limit is given. -/
theorem hasDerivAt_hardSphere_bulkFreeEnergy_of_limit
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    HasDerivAt f (deriv f d) d := by
  let _ := thermodynamic_neBot hd.1.le
  let l := derivWithin f (Iio d) d
  let r := derivWithin f (Ioi d) d
  let xL := -l / T.val
  let xR := -r / T.val
  have hx : xL ≤ xR := by
    by_contra h
    have hGap : 0 < xL - xR := sub_pos.mpr (lt_of_not_ge h)
    let η := (xL - xR) / 4
    have hη : 0 < η := div_pos hGap (by norm_num)
    obtain ⟨γ, hγ, hBand⟩ := eventually_hardSphere_vacancyLogGain_band_mass a T hd hDilute
      hη (by norm_num : (0 : ℝ) < 1 / 2) hf hLim
    obtain ⟨b, n, hn, hLo, hHi, hM⟩ := hBand.exists
    let z : (Fin 3 → Fin n) → Torus b.side := torusMeshCenter b.side
    let Q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z
    let X (p : CanonicalLoopSample b) := vacancyLogGain (confinedVacancyWeight b a T) (Q p)
    let E := {p | γ * b.volume ≤ ((Q p).1 : ℝ) ∧ γ * b.volume ≤ ((Q p).2 : ℝ) ∧
      xL - η < X p ∧ X p < xR + η}
    have hM' : 1 - (1 / 2 : ℝ) ≤ (canonicalLoopMeasure b (.hardSphere a) T).real E := hM
    have hE : E = ∅ := by
      ext p
      constructor
      · intro hp
        have hLo := hp.2.2.1
        have hHi := hp.2.2.2
        have hEmpty : False := by dsimp only [η] at hLo hHi; linarith
        exact hEmpty.elim
      · exact False.elim
    rw [hE, measureReal_empty] at hM'
    norm_num at hM'
  have hd' : d ∈ interior (Ioo 0 D) := by simpa only [interior_Ioo] using hd
  have hEq : l = r := le_antisymm (hf.leftDeriv_le_rightDeriv_of_mem_interior hd')
    (neg_le_neg_iff.mp ((div_le_div_iff_of_pos_right T.property).mp hx))
  have hDeriv : HasDerivAt f l d := by
    apply hasDerivAt_iff_tendsto_slope_left_right.mpr
    have hL := hf.hasDerivWithinAt_leftDeriv_of_mem_interior hd'
    have hR := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hd'
    refine ⟨(hasDerivWithinAt_iff_tendsto_slope' (show d ∉ Iio d from lt_irrefl d)).mp hL, ?_⟩
    change Tendsto (slope f d) (𝓝[>] d) (𝓝 l)
    rw [hEq]
    exact (hasDerivWithinAt_iff_tendsto_slope' (show d ∉ Ioi d from lt_irrefl d)).mp hR
  rw [hDeriv.deriv]
  exact hDeriv

end
end BoseEinstein
