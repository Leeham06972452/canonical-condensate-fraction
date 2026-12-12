import BoseEinstein.CanonicalColdLocalizedBridgeMoment
import BoseEinstein.CanonicalMarkedColdCoverProfile

/-! # The localized weighted Wiener cover majorant for cold arcs -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.FreeVisits
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The full weighted incidence has a positive localized heat majorant,
with a factor linear in the tilt and constants independent of the
chosen finite site list and of the parent inverse temperature. -/
theorem exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_localizedHeat
    {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C ≠ ∞ ∧
      ∀ (b : Box), 2 * (t + t) ≤ b.side.val ^ 2 → ∀ {m : ℕ}, 0 < m →
        ∀ (S : Finset (Child m)) (center : Child m → Torus b.side),
        (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
        2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m →
        ∀ {E : Set (ConfigurationPath 1 b.side)}, MeasurableSet E →
        ∀ {A : Set (Torus b.side)}, IsOpen A →
        (∀ i ∈ S, ∀ x, torusDistance b.side (center i) x ≤ R → x ∈ A) →
        ∀ (d : Torus b.side → ℝ), (∀ x, 0 ≤ d x) →
        (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) →
        ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → ∀ e : LabelledEndpoints (b.withParticles 1),
          bridgeEndpointKernel (b.withParticles 1) (t + t)
            (fun ω ↦ ENNReal.ofReal (Real.exp (z * testedMeshVisitorWeight S center R q η E ω) - 1)) e ≤
              (ENNReal.ofReal z * C) * coldSingletonLocalizedHeatTest b (4 * (t + t))
                (fun x ↦ Real.exp (-c * d x ^ 2 / (t + t))) e := by
  obtain ⟨M, hM, hMoment⟩ := exists_uniform_bridgeEndpointKernel_meshVisitorExp_le ht
    (show 0 ≤ 4 * η by positivity)
  obtain ⟨c, C, hc, hC, hBridge⟩ := exists_bridgeEndpointKernel_scaledExpSub_le_localizedHeat (add_pos ht ht) hM
  refine ⟨c, C, hc, hC, ?_⟩
  intro b hSide m hm S center hHome q R hRad E hE A hA hCover d hd₀ hd z hz₀ hz e
  let L := b.side
  let F := testedMeshVisitorWeight S center R q η E
  have hF : Measurable F := measurable_testedMeshVisitorWeight S center R q η hE
  have hF₀ : ∀ ω, 0 ≤ F ω := testedMeshVisitorWeight_nonneg S center R q hη E
  have hOff (ω : ConfigurationPath 1 L) (h : ω ∉ coldArcVisit L A) : F ω = 0 := by
    have hNo : canonicalPathVisitedSites S center R ω = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiS, s, hs⟩ := Finset.mem_filter.mp hi
      exact h ⟨s, hCover i hiS _ ((torusDistance_comm L _ _).le.trans hs)⟩
    by_cases hω : ω ∈ E <;> simp [F, testedMeshVisitorWeight, hω, hNo]
  have hT : t ≤ L.val ^ 2 := (show t ≤ 2 * (t + t) by linarith).trans hSide
  have hEq (ω : ConfigurationPath 1 L) : 4 * F ω = testedMeshVisitorWeight S center R q (4 * η) E ω := by
    by_cases hω : ω ∈ E
    · simp only [F, testedMeshVisitorWeight, indicator_of_mem hω]
      ring
    · simp [F, testedMeshVisitorWeight, hω]
  apply hBridge b hSide hA d hd₀ hd hF hF₀ hOff hz₀ hz e
  simp_rw [hEq]
  exact hMoment L hm hT S center hHome q hRad E e

/-- A concrete profile for the union of the tested closed balls. Enlarge
the open support to radius `R+1` to include each sphere boundary. -/
theorem exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_coverHeat
    {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C ≠ ∞ ∧
      ∀ (b : Box), 2 * (t + t) ≤ b.side.val ^ 2 → ∀ {m : ℕ}, 0 < m →
        ∀ (S : Finset (Child m)) (hS : S.Nonempty) (center : Child m → Torus b.side),
        (∀ i ∈ S, center i ∈ torusMeshCell b.side i) → ∀ (q : ℕ) {R : ℝ},
        2 * (R + 3) < (q : ℝ) * torusMeshWidth b.side m →
        ∀ {E : Set (ConfigurationPath 1 b.side)}, MeasurableSet E →
        ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → ∀ e : LabelledEndpoints (b.withParticles 1),
          letI : Nonempty S := hS.coe_sort
          bridgeEndpointKernel (b.withParticles 1) (t + t)
            (fun ω ↦ ENNReal.ofReal (Real.exp (z * testedMeshVisitorWeight S center R q η E ω) - 1)) e ≤
              (ENNReal.ofReal z * C) * coldSingletonLocalizedHeatTest b (4 * (t + t))
                (fun x ↦ Real.exp (-c * coldCoverDistance b.side (R + 1) (fun i : S ↦ center i.val) x ^ 2 / (t + t))) e := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_bridgeEndpointKernel_scaledMeshVisitorWeight_le_localizedHeat ht hη
  refine ⟨c, C, hc, hC, ?_⟩
  intro b hSide m hm S hS center hHome q R hRad E hE z hz₀ hz e
  have : Nonempty S := hS.coe_sort
  let a (i : S) := center i.val
  let D := coldCoverDistance b.side (R + 1) a
  have hA := isOpen_coldCoverRegion b.side (R + 1) a
  have hCover (i : Child m) (hi : i ∈ S) (x : Torus b.side) (hx : torusDistance b.side (center i) x ≤ R) :
      x ∈ coldCoverRegion b.side (R + 1) a := ⟨⟨i, hi⟩, hx.trans_lt (lt_add_one R)⟩
  exact h b hSide hm S center hHome q hRad hE hA hCover D (coldCoverDistance_nonneg b.side (R + 1) a)
    (coldCoverDistance_le_torusDistance b.side (R + 1) a) hz₀ hz e

end
end BoseEinstein
