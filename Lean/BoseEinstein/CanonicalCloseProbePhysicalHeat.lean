import BoseEinstein.CanonicalCloseProbeThinBridge
import BoseEinstein.CanonicalMarkedColdCoverProfile

/-! # Full sparse-volume gain for the physical fixed-cardinality probes -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private halfGridOffset from BoseEinstein.CanonicalCloseShiftedChildMesh

noncomputable section

set_option maxHeartbeats 1000000

private theorem measurableSet_halfShiftedTorusParentCell (L : SideLength) {m n : ℕ}
    (s : Fin 3 → Bool) (i : Child m) :
    MeasurableSet (halfShiftedTorusParentCell L (n := n) s i) :=
  (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const)
    (measurableSet_torusMeshCell L i)

private theorem volume_halfShiftedTorusParentCell (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (s : Fin 3 → Bool) (i : Child m) :
    (volume : Measure (Torus L)) (halfShiftedTorusParentCell L (n := n) s i) =
      ENNReal.ofReal (torusMeshWidth L m ^ 3) := by
  let t : Torus L := fun j ↦ (halfGridOffset (torusMeshWidth L (m * n)) (s j) : AddCircle L.val)
  change (volume : Measure (Torus L)) ((fun x : Torus L ↦ x - t) ⁻¹' torusMeshCell L i) = _
  rw [(measurePreserving_sub_right volume t).measure_preimage
    (measurableSet_torusMeshCell L i).nullMeasurableSet, volume_torusMeshCell L hm]

private theorem iUnion_halfShiftedTorusParentCell (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (s : Fin 3 → Bool) :
    (⋃ i : Child m, halfShiftedTorusParentCell L (n := n) s i) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  let t : Torus L := fun j ↦ (halfGridOffset (torusMeshWidth L (m * n)) (s j) : AddCircle L.val)
  obtain ⟨i, hi⟩ := exists_mem_torusMeshCell L hm (x - t)
  exact mem_iUnion.mpr ⟨i, hi⟩

private theorem halfShiftedParent_subset_closeCover_of_inter_probe {G : Type*} [AddCommGroup G]
    (L : SideLength) {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (index : Child n ≃ G)
    (shape : Finset G) (S : Finset (Child k)) (R : ℝ) (s : Fin 3 → Bool) (offset : Child m → G)
    {Q : ℝ} (hQ : R + 3 * torusMeshWidth L m < Q) (parent : Child m)
    (hMeet : (closeChildProbeRegion L hn index shape S R s offset ∩
      halfShiftedTorusParentCell L (n := n) s parent).Nonempty) :
    halfShiftedTorusParentCell L (n := n) s parent ⊆
      coldCoverRegion L Q (fun i : S ↦ torusMeshCenter L i.val) := by
  obtain ⟨x, hx, hxP⟩ := hMeet
  simp only [closeChildProbeRegion, mem_iUnion] at hx
  obtain ⟨i, ⟨site, hSite, y, hyP, hyB⟩, _, hi⟩ := hx
  have hEq : shiftedMeshParent hn i = parent := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_halfShiftedTorusParentCell L (n := n) hm s hne)
      (halfShiftedTorusMeshCell_subset_parent L hn s i hi) hxP
  rw [hEq] at hyP
  intro w hw
  refine ⟨⟨site, hSite⟩, ?_⟩
  have hD := torusDistance_le_of_mem_halfShiftedTorusParentCell L hm s parent hyP hw
  exact ((torusDistance_triangle L (torusMeshCenter L site) y w).trans (add_le_add hyB hD)).trans_lt hQ

/-- For each physical probe realization, the weighted cut insertion is at
most a localized positive heat kernel times the full parent-volume
fraction and the exact exponential charge. -/
theorem exists_bridgeEndpointKernel_physicalThinCloseProbe_le_localizedHeat
    {t W : ℝ} (ht : 0 < t) (hW : 0 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Box),
      t ≤ b.side.val ^ 2 → ∀ {m n k : ℕ} (_hm : 0 < m) (hn : 0 < n),
      3 * torusMeshWidth b.side m ≤ W →
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (index : Child n ≃ G) (shape : Finset G)
        (S : Finset (Child k)) [Nonempty S] (R Q : ℝ),
      R + 3 * torusMeshWidth b.side m < Q →
      ∀ (s : Fin 3 → Bool) (offset : Child m → G) (z : ℝ) (e : LabelledEndpoints (b.withParticles 1)),
        bridgeEndpointKernel (b.withParticles 1) (t + t) (fun ω ↦ ENNReal.ofReal
          (Real.exp (closeProbeArcScore b.side (closeChildProbeRegion b.side hn index shape S R s offset)
            (subperiodCutTime t t ht ht) z ω) - 1)) e ≤
        (ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * C) *
          coldSingletonLocalizedHeatTest b (4 * t + 4 * t)
            (fun x ↦ Real.exp (-(2 * c) *
              coldCoverDistance b.side Q (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (4 * t + 4 * t))) e := by
  obtain ⟨c, hc, C, hC, hThin⟩ := exists_bridgeEndpointKernel_thinCloseProbe_le_localizedHeat ht hW
  refine ⟨c, hc, C, hC, ?_⟩
  intro b hSide m n k hm hn hWidth G _ _ index shape S _ R Q hQ s offset z e
  let L := b.side
  let U := closeChildProbeRegion L hn index shape S R s offset
  let P := halfShiftedTorusParentCell L (m := m) (n := n) s
  let center (i : S) := torusMeshCenter L i.val
  exact hThin b hSide (U := U) (A := coldCoverRegion L Q center)
    (measurableSet_closeChildProbeRegion L hn index shape S R s offset)
    (isOpen_coldCoverRegion L Q center) P (measurableSet_halfShiftedTorusParentCell L s)
    (pairwise_disjoint_halfShiftedTorusParentCell L hm s) (iUnion_halfShiftedTorusParentCell L hm s)
    (fun i _ _ hx hy ↦ (torusDistance_le_of_mem_halfShiftedTorusParentCell L hm s i hx hy).trans hWidth)
    (halfShiftedParent_subset_closeCover_of_inter_probe L hm hn index shape S R s offset hQ)
    _ (fun i ↦ by
      rw [show (volume : Measure (Torus L)) (P i) = _ from volume_halfShiftedTorusParentCell L hm s i]
      exact volume_closeChildProbeRegion_inter_parent_le_fraction L hm hn index shape S R s offset i)
    (coldCoverDistance L Q center) (coldCoverDistance_nonneg L Q center)
    (coldCoverDistance_le_torusDistance L Q center) z e

/-- Each degree of the actual close-probe Laplace expansion is bounded
by the integrated Gibbs affine moment with the thin-volume charge. -/
theorem exists_canonicalColdCloseProbeCoefficient_le_affineHeatMoment {t W : ℝ} (ht : 0 < t) (hW : 0 ≤ W) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Box),
      t ≤ b.side.val ^ 2 → ∀ {m n k : ℕ} (_hm : 0 < m) (hn : 0 < n),
      3 * torusMeshWidth b.side m ≤ W →
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (index : Child n ≃ G) (shape : Finset G)
        (S : Finset (Child k)) [Nonempty S] (R Q : ℝ),
      R + 3 * torusMeshWidth b.side m < Q →
      ∀ (s : Fin 3 → Bool) (offset : Child m → G) (z : ℝ)
        (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
        (hShort : t + t < T.val⁻¹ / 2) (N j : ℕ),
      0 < partitionFunction (hardSphereEigenenergy (b.withParticles N) a) T →
      0 < partitionFunction (hardSphereEigenenergy (b.withParticles (N + j)) a) T →
      let P := closeChildProbeRegion b.side hn index shape S R s offset
      let ψ := fun x ↦ Real.exp (-(2 * c) *
        coldCoverDistance b.side Q (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / (4 * t + 4 * t))
      let q := ENNReal.ofReal (Real.exp z - 1) * ((shape.card : ℝ≥0∞) / (Fintype.card G : ℝ≥0∞)) * C
      ∃ g : Torus b.side → ColdTorusL2 b.side,
        (∀ y, g y =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side (4 * t + 4 * t) ψ x y : ℂ)) ∧
        canonicalColdUnorderedScoreCoefficient (b.withParticles (N + j)) a T α (t + t) (add_pos ht ht)
          hShort j (closeProbeArcScore b.side P (subperiodCutTime t t ht ht) z) ≤
            (j.factorial : ℝ≥0∞)⁻¹ * q ^ j *
              ∫⁻ y : Configuration (b.withParticles j),
                ENNReal.ofReal (coldSmearedProductAffineMoment b N j a T (t + t) (fun i ↦ g (y i))) := by
  obtain ⟨c, hc, C, hC, hProbe⟩ := exists_bridgeEndpointKernel_physicalThinCloseProbe_le_localizedHeat ht hW
  refine ⟨c, hc, C, hC, ?_⟩
  intro b hSide m n k hm hn hWidth G _ _ index shape S _ R Q hQ s offset z a T α hShort N j hA hB P ψ q
  have hh : 0 < 4 * t + 4 * t := by positivity
  have hψ : Measurable ψ := ((continuous_coldCoverDistance b.side Q
    (fun i : S ↦ torusMeshCenter b.side i.val)).measurable.pow_const 2 |>.const_mul (-(2 * c)) |>.div_const _).exp
  have hψB (x : Torus b.side) : ψ x ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) (sq_nonneg _)) hh.le
  have hP : MeasurableSet P := measurableSet_closeChildProbeRegion b.side hn index shape S R s offset
  exact exists_canonicalColdUnorderedScoreCoefficient_le_affineHeatMoment b N j a T α (t + t) (add_pos ht ht)
    hShort (measurable_closeProbeArcScore b.side hP (subperiodCutTime t t ht ht) z) q hh hψ hψB
    (hProbe b hSide hm hn hWidth index shape S R Q hQ s offset z) hA hB

end
end BoseEinstein
