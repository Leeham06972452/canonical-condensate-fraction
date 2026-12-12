import BoseEinstein.WarmQuarterThermalBathBins

/-! The actual local insertion loss is estimated on the two simultaneous
physical bath clocks, with the exact root measure and sector weight. -/

namespace BoseEinstein

open Classical MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

open private canonicalLoopBranch from BoseEinstein.CanonicalVacancyHalves
open private warmQuarterThermalSelfContact from BoseEinstein.WarmQuarterThermalSelfContact
open private warmQuarterThermalLegBinPath_branch1 warmQuarterThermalLegBinPath_branch2
  from BoseEinstein.WarmQuarterThermalBathBins

noncomputable section

/-- The exact weighted bath-bin contact expectation at a prescribed inserted root. -/
def warmQuarterThermalBathBinCost (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (q : ℝ≥0∞) (n : ℕ) {m : ℕ}
    (branch : Bool) (i : Fin (n + 1)) (j : Fin m) (x : Torus b.side) : ℝ≥0∞ :=
  let B := b.withParticles (b.particles - (n + 1))
  let w := fun x ↦ strength * D.indicator (1 : Torus b.side → ℝ) x
  sparseProbeBinContactExpectation b.side (confinementRange v)
    (Bridge.law.map (warmQuarterThermalLegBinPath b T branch i j x))
    (sparseProbeBathIntensity B v T w q branch (sparseProbePhaseMeshTime m j.castSucc)
      (sparseProbePhaseMeshBathSuffix j))

theorem measurable_warmQuarterThermalBathBinCost (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (q : ℝ≥0∞) (n : ℕ) {m : ℕ}
    (branch : Bool) (i : Fin (n + 1)) (j : Fin m) (hq : q ≠ ∞)
    [IsFiniteMeasure (canonicalStaticFieldTiltedLaw (b.withParticles (b.particles - (n + 1))) v T
      (fun x ↦ strength * D.indicator (1 : Torus b.side → ℝ) x) (-1))] :
    Measurable (warmQuarterThermalBathBinCost b v T D strength q n branch i j) := by
  let B := b.withParticles (b.particles - (n + 1))
  let w := fun x ↦ strength * D.indicator (1 : Torus b.side → ℝ) x
  let σ := sparseProbeBathIntensity B v T w q branch (sparseProbePhaseMeshTime m j.castSucc)
    (sparseProbePhaseMeshBathSuffix j)
  have : IsFiniteMeasure σ := by
    unfold σ sparseProbeBathIntensity
    exact Measure.smul_finite _ hq
  let H (p : ConfigurationPath 1 b.side × ConfigurationPath 1 b.side) :=
    (sparseProbeBinContact b.side (confinementRange v)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
  have hH : Measurable H := measurable_const.indicator (measurableSet_sparseProbeBinContact _ _)
  let F (p : Torus b.side × Bridge.Noise) := warmQuarterThermalLegBinPath b T branch i j p.1 p.2
  have hF : Measurable F := measurable_warmQuarterThermalLegBinPath b T branch i j
  have hFun (x : Torus b.side) :
      warmQuarterThermalBathBinCost b v T D strength q n branch i j x = ∫⁻ β, (∫⁻ z, H (F (x, β), z) ∂σ) ∂Bridge.law :=
    lintegral_map hH.lintegral_prod_right' (hF.comp measurable_prodMk_left)
  change Measurable (fun x ↦ warmQuarterThermalBathBinCost b v T D strength q n branch i j x)
  simp only [hFun]
  exact (hH.lintegral_prod_right'.comp hF).lintegral_prod_right'

private theorem warmQuarterThermalBath_binCover (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (n : ℕ) {m : ℕ} (hm : 0 < m)
    (p : CanonicalLoopSample (b.withParticles (b.particles - (n + 1))))
    (z : Torus b.side × Bridge.Noise)
    (hEnd : ∀ a : Fin 3, z.2 a 0 = 0 ∧ z.2 a 1 = 0)
    (hLoss : (p, zeroWindingCycleSample b (T.val⁻¹ / 2) (Nat.succ_pos n) z) ∈
      warmQuarterThermalBathContactLoss b v T D n) :
    z.1 ∈ D ∧ ∃ (branch : Bool) (i : Fin (n + 1)) (j : Fin m)
      (l : Fin (b.particles - (n + 1))),
      (warmQuarterThermalLegBinPath b T branch i j z.1 z.2,
        sparseProbeBathBin (b.withParticles (b.particles - (n + 1))) T branch
          (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshBathSuffix j) l p)
        ∈ sparseProbeBinContact b.side (confinementRange v) := by
  let k := n + 1
  let t := T.val⁻¹ / 2
  let B := b.withParticles (b.particles - k)
  let C := b.withParticles k
  let γ := zeroWindingCycleSample b t (Nat.succ_pos n) z
  have hRoot : closedCycleRootPosition C 0 γ = z.1 := by
    funext a
    change zeroWindingCyclePos b t k z.1 z.2 (meshTime (cycleEvenIdx (0 : Fin k)) 0) a = z.1 a
    have hTime : meshTime (cycleEvenIdx (0 : Fin k)) 0 = 0 := by
      apply Subtype.ext
      simp [meshTime, cycleEvenIdx]
    rw [hTime]
    simp [zeroWindingCyclePos, (hEnd a).1]
  have hD : closedCycleRootPosition C 0 γ ∈ D := hLoss.1.1
  rw [hRoot] at hD
  refine ⟨hD, ?_⟩
  have hSep : (p, γ) ∉ separatedBathAndCycle b v t (b.particles - k) k := hLoss.1.2
  have hSelf : ((default : CanonicalLoopSample (b.withParticles 0)), γ) ∈ separatedBathAndCycle b v t 0 k := by
    have hh : γ ∉ warmQuarterThermalSelfContact b v t n := hLoss.2
    exact not_not.mp hh
  unfold separatedBathAndCycle at hSep
  change ¬ (_ ∧ _) at hSep
  simp only [not_and_or, not_forall, not_lt] at hSep
  rcases hSep with ⟨a, l, i, hOld⟩ | ⟨a, i, j, hij, hNew⟩
  · obtain ⟨j, s, hs⟩ := exists_sparseProbePhaseMeshTime_bin hm a
    rcases hOld with h₁ | h₂
    · refine ⟨false, i, j, l, s, ?_⟩
      rw [warmQuarterThermalLegBinPath_branch1 b T (Nat.succ_pos n), sparseProbeBathBin_uniformPhase_apply, hs,
        torusDistance_comm]
      exact h₁
    · refine ⟨true, i, j, l, s, ?_⟩
      rw [warmQuarterThermalLegBinPath_branch2 b T (Nat.succ_pos n) i j z hEnd,
        sparseProbeBathBin_uniformPhase_apply, hs, torusDistance_comm]
      exact h₂
  · exact (hNew.elim (fun h ↦ (not_lt_of_ge h) (hSelf.2 a i j hij).1)
      (fun h ↦ (not_lt_of_ge h) (hSelf.2 a i j hij).2)).elim

set_option maxHeartbeats 3000000 in
/-- Local bath contact mass, with the exact canonical sector weight, is
at most the root integral of the sum of physical bin costs. -/
theorem warmQuarterThermalBathContactLoss_le_binCosts (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (strength : ℝ) (q : ℝ≥0∞) (n : ℕ)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    {m : ℕ} (hm : 0 < m) :
    q * warmQuarterCycleProposalLaw b v T D strength n (warmQuarterThermalBathContactLoss b v T D n) ≤
      (ENNReal.ofReal b.volume)⁻¹ * ∫⁻ x in D,
        ∑ branch : Bool, ∑ i : Fin (n + 1), ∑ j : Fin m,
          warmQuarterThermalBathBinCost b v T D strength q n branch i j x := by
  let k := n + 1
  let B := b.withParticles (b.particles - k)
  let t := T.val⁻¹ / 2
  let C := b.withParticles k
  let f := D.indicator (1 : Torus b.side → ℝ)
  let w := fun x ↦ strength * f x
  let μ := canonicalStaticFieldTiltedLaw B v T f (-strength)
  let ρ := uniformInsertedRoot b.side
  let F := zeroWindingCycleSample b t (Nat.succ_pos n)
  let E := warmQuarterThermalBathContactLoss b v T D n
  have hf : Measurable f := measurable_const.indicator hD
  have hF (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hBath
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hF) _
  have hLaw : canonicalStaticFieldTiltedLaw B v T w (-1) = μ :=
    canonicalStaticFieldTiltedLaw_repulsive_scale B v T hBath hf hF strength
  have hE : MeasurableSet E := by
    have hSelf : MeasurableSet (warmQuarterThermalSelfContact b v t n) :=
      (measurable_const.prodMk measurable_id)
      (measurableSet_separatedBathAndCycle b v t 0 k).compl
    exact (((measurable_closedCycleRootPosition C 0).comp measurable_snd hD).inter
      (measurableSet_separatedBathAndCycle b v t (b.particles - k) k).compl).inter
      (measurable_snd hSelf).compl
  let N := ρ.prod (Bridge.law.prod μ)
  let J (p : Torus b.side × (Bridge.Noise × CanonicalLoopSample B)) := (p.2.2, F (p.1, p.2.1))
  have hJ : MeasurePreserving J N (warmQuarterCycleProposalLaw b v T D strength n) := by
    have hFmp : MeasurePreserving F (ρ.prod Bridge.law) (zeroWindingCycleLaw b t (Nat.succ_pos n)) :=
      ⟨measurable_zeroWindingCycleSample b t (Nat.succ_pos n), rfl⟩
    exact Measure.measurePreserving_swap.comp
      ((hFmp.prod (MeasurePreserving.id μ)).comp (measurePreserving_prodAssoc ρ Bridge.law μ).symm)
  have hEnd : ∀ᵐ ω : Bridge.Noise ∂Bridge.law, ∀ a : Fin 3, ω a 0 = 0 ∧ ω a 1 = 0 :=
    ae_all_iff.mpr fun a ↦
      (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).quasiMeasurePreserving.ae bridge_endpoints
  let H (branch : Bool) (i : Fin k) (j : Fin m) (l : Fin B.particles)
      (p : Torus b.side × (Bridge.Noise × CanonicalLoopSample B)) : ℝ≥0∞ :=
    (sparseProbeBinContact b.side (confinementRange v)).indicator 1
      (warmQuarterThermalLegBinPath b T branch i j p.1 p.2.1,
        sparseProbeBathBin B T branch (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j) l p.2.2)
  let W (p : Torus b.side × (Bridge.Noise × CanonicalLoopSample B)) :=
    ∑ branch : Bool, ∑ i : Fin k, ∑ j : Fin m, ∑ l : Fin B.particles, H branch i j l p
  have hH (branch : Bool) (i : Fin k) (j : Fin m) (l : Fin B.particles) : Measurable (H branch i j l) :=
    (measurable_const.indicator (measurableSet_sparseProbeBinContact _ _)).comp
      (((measurable_warmQuarterThermalLegBinPath b T branch i j).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        ((measurable_sparseProbeBathBin B T branch _ _ l).comp measurable_snd.snd))
  have hW : Measurable W := Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ hH _ _ _ _
  have hPoint : (J ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤ᵐ[N] fun p ↦ D.indicator (fun _ ↦ W p) p.1 := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae hEnd)] with p hp
    by_cases hl : p ∈ J ⁻¹' E
    · obtain ⟨hRoot, branch, i, j, l, hHit⟩ := warmQuarterThermalBath_binCover b v T n hm p.2.2 (p.1, p.2.1) hp hl
      rw [indicator_of_mem hl, indicator_of_mem hRoot]
      have hOne : H branch i j l p = 1 := indicator_of_mem hHit _
      rw [← hOne]
      calc
        _ ≤ ∑ h : Fin B.particles, H branch i j h p :=
          Finset.single_le_sum (f := fun h ↦ H branch i j h p) (fun _ _ ↦ zero_le) (Finset.mem_univ l)
        _ ≤ ∑ bin : Fin m, ∑ h : Fin B.particles, H branch i bin h p :=
          Finset.single_le_sum (f := fun bin ↦ ∑ h : Fin B.particles, H branch i bin h p) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
        _ ≤ ∑ leg : Fin k, ∑ bin : Fin m, ∑ h : Fin B.particles, H branch leg bin h p :=
          Finset.single_le_sum (f := fun leg ↦ ∑ bin : Fin m, ∑ h : Fin B.particles, H branch leg bin h p) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        _ ≤ W p := by
          unfold W
          exact Finset.single_le_sum (f := fun tag ↦ ∑ leg : Fin k, ∑ bin : Fin m, ∑ h : Fin B.particles, H tag leg bin h p) (fun _ _ ↦ zero_le) (Finset.mem_univ branch)
    · rw [indicator_of_notMem hl]; exact zero_le
  have hSum (x : Torus b.side) :
      (∫⁻ z in Set.univ, q * W (x, z) ∂Bridge.law.prod μ) =
        ∑ branch : Bool, ∑ i : Fin k, ∑ j : Fin m,
          warmQuarterThermalBathBinCost b v T D strength q n branch i j x := by
    rw [Measure.restrict_univ]
    have hs : Measurable (fun z ↦ q * W (x, z)) :=
      (hW.comp measurable_prodMk_left).const_mul _
    rw [lintegral_prod _ hs.aemeasurable]
    have hEq (branch : Bool) (i : Fin k) (j : Fin m) :
        warmQuarterThermalBathBinCost b v T D strength q n branch i j x =
          ∫⁻ β, q * ∫⁻ p, ∑ l : Fin B.particles, H branch i j l (x, β, p) ∂μ ∂Bridge.law := by
      change sparseProbeBinContactExpectation B.side (confinementRange v)
        (Bridge.law.map (warmQuarterThermalLegBinPath b T branch i j x))
        (sparseProbeBathIntensity B v T w q branch (sparseProbePhaseMeshTime m j.castSucc)
          (sparseProbePhaseMeshBathSuffix j)) = _
      rw [sparseProbeBinContactExpectation_eq_tilted, hLaw]
      apply lintegral_map
      · apply Measurable.const_mul
        let G (a : ConfigurationPath 1 b.side × CanonicalLoopSample B) : ℝ≥0∞ :=
          ∑ l : Fin B.particles, (sparseProbeBinContact b.side (confinementRange v)).indicator 1
            (a.1, sparseProbeBathBin B T branch (sparseProbePhaseMeshTime m j.castSucc)
              (sparseProbePhaseMeshBathSuffix j) l a.2)
        have hG : Measurable G := Finset.measurable_sum _ fun l _ ↦
          (measurable_const.indicator (measurableSet_sparseProbeBinContact _ _)).comp
            (measurable_fst.prodMk ((measurable_sparseProbeBathBin B T branch _ _ l).comp measurable_snd))
        exact hG.lintegral_prod_right'
      · exact (measurable_warmQuarterThermalLegBinPath b T branch i j).comp measurable_prodMk_left
    symm
    simp_rw [hEq]
    have hInner (branch : Bool) (i : Fin k) (j : Fin m) : Measurable (fun β : Bridge.Noise ↦
        q * ∫⁻ p : CanonicalLoopSample B, ∑ l : Fin B.particles, H branch i j l (x, β, p) ∂μ) :=
      ((Finset.measurable_sum _ fun l _ ↦ (hH branch i j l).comp measurable_prodMk_left).lintegral_prod_right').const_mul _
    simp_rw [← lintegral_finsetSum _ (fun j _ ↦ hInner _ _ j),
      ← lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hInner _ i j)]
    rw [← lintegral_finsetSum _ (fun branch _ ↦ Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ hInner branch i j)]
    apply lintegral_congr
    intro β
    have hInnerH (branch : Bool) (i : Fin k) (j : Fin m) :
        Measurable (fun p : CanonicalLoopSample B ↦ ∑ l : Fin B.particles, H branch i j l (x, β, p)) :=
      Finset.measurable_sum _ fun l _ ↦
        (hH branch i j l).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hWpoint : (fun p : CanonicalLoopSample B ↦ q * W (x, β, p)) =
        fun p ↦ ∑ branch : Bool, ∑ i : Fin k, ∑ j : Fin m,
          q * (∑ l : Fin B.particles, H branch i j l (x, β, p)) := by
      funext p
      simp only [W, Finset.mul_sum]
    rw [hWpoint, lintegral_finsetSum _ (fun branch _ ↦ Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ (hInnerH branch i j).const_mul _)]
    simp_rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ (hInnerH _ i j).const_mul _),
      lintegral_finsetSum _ (fun j _ ↦ (hInnerH _ _ j).const_mul _),
      lintegral_const_mul _ (hInnerH _ _ _)]
  rw [← hJ.measure_preimage hE.nullMeasurableSet, ← lintegral_indicator_one (hJ.measurable hE)]
  refine (mul_le_mul' le_rfl (lintegral_mono_ae hPoint)).trans_eq ?_
  have hI : Measurable (fun p : Torus b.side × (Bridge.Noise × CanonicalLoopSample B) ↦
      D.indicator (fun _ ↦ W p) p.1) := by
    have hEq : (fun p : Torus b.side × (Bridge.Noise × CanonicalLoopSample B) ↦
      D.indicator (fun _ ↦ W p) p.1) = (Prod.fst ⁻¹' D).indicator W := by
      funext p
      by_cases hp : p.1 ∈ D <;> simp [hp]
    rw [hEq]
    exact hW.indicator (measurable_fst hD)
  rw [← lintegral_const_mul _ hI, lintegral_prod _ (hI.const_mul _).aemeasurable]
  have hRewrite (x : Torus b.side) :
      (∫⁻ z : Bridge.Noise × CanonicalLoopSample B, q * D.indicator (fun _ ↦ W (x, z)) x
        ∂Bridge.law.prod μ) =
      D.indicator (fun x ↦ ∫⁻ z in Set.univ, q * W (x, z) ∂Bridge.law.prod μ) x := by
    by_cases hx : x ∈ D <;> simp [hx]
  simp_rw [hRewrite, hSum]
  rw [lintegral_indicator hD]
  unfold ρ uniformInsertedRoot
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rfl

end
end BoseEinstein





