import BoseEinstein.CanonicalColdSingletonAntiHeat
import BoseEinstein.SingletonFreeLaw

/-! # The full physical affine moment of one cold removed arc -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

open private exists_normalHeat_smearedNorm_measurable_bound
  measurable_coldOrderedPositionWeight coldOrderedPositionWeight_relabel from BoseEinstein.CanonicalColdNormalHeat
open private ofReal_tsum_div_le from BoseEinstein.CanonicalColdSingletonAntiHeat

noncomputable section

set_option maxHeartbeats 1800000 in
private theorem exists_singletonNormalHeat_measurable_bound
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let B := b.withParticles (m + 1)
    ∃ H : Configuration (b.withParticles 1) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (coldSmearedProductNormalMoment b m 1 a T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) = ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x)) X)
        ∂canonicalCutLaw B (.hardSphere a) T := by
  intro B
  let P := Configuration (b.withParticles 1)
  let E := HardSphereEigenIndex B a
  let : Countable E := countable_hardSphereEigenIndex B a
  let W := boltzmannWeight (hardSphereEigenenergy B a) T
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let G := coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x))
  choose U hUm hUb hUeq using fun j : E ↦ exists_normalHeat_smearedNorm_measurable_bound b m 1 a hh hψ hψB g hg j
  have hU (j : E) : Measurable (fun z : P ↦ ENNReal.ofReal (W j) * U j z) := (hUm j).const_mul _
  have hSum : Measurable (fun z : P ↦ ∑' j : E, ENNReal.ofReal (W j) * U j z) := Measurable.tsum hU
  refine ⟨fun z ↦ Z⁻¹ * (∑' j : E, ENNReal.ofReal (W j) * U j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    let N (j : E) := ‖hardSphereSmearedAnnihilationProduct b a.val m 1
      (fun i ↦ g (z i)) (hardSphereEigenbasis B a j)‖ ^ 2
    change ENNReal.ofReal ((∑' j : E, W j * N j) / interactionPartitionFunction B (.hardSphere a) T) ≤ _
    refine (ofReal_tsum_div_le hZ (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
      (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
  · have hG : Measurable G :=
      measurable_coldOrderedPositionWeight B 1 (Real.continuous_sqrt.measurable.comp hψ)
    have hG₀ (x) : 0 ≤ G x := Finset.sum_nonneg fun e _ ↦ Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
    have hGB (x) : G x ≤ (Fintype.card (Fin 1 ↪ Fin B.particles) : ℝ) := by
      change (∑ e : Fin 1 ↪ Fin B.particles, ∏ i, Real.sqrt (ψ (x (e i)))) ≤ _
      simp only [Fin.prod_univ_one]
      calc
        _ ≤ ∑ _ : Fin 1 ↪ Fin B.particles, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB (x (e 0)))
        _ = _ := by simp
    have hDiag := canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace B a T hZ hG hG₀ hGB
      (coldOrderedPositionWeight_relabel B 1 _)
    have hEq : (∑' j : E, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z)) =
        Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw B (.hardSphere a) T) :=
      (tsum_congr fun j ↦ congrArg (ENNReal.ofReal (W j) * ·) (hUeq j)).trans hDiag.symm
    rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
    change Z⁻¹ * (∑' j : E, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) = _
    rw [show (∑' j : E, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) =
        ∑' j : E, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z) from
      tsum_congr fun j ↦ lintegral_const_mul _ (hUm j)]
    rw [hEq, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem ofReal_weighted_add_le {r x y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {X Y : ℝ≥0∞} (hx : ENNReal.ofReal x ≤ X) (hy : ENNReal.ofReal y ≤ Y) :
    ENNReal.ofReal ((1 - r) * x + r * y) ≤ ENNReal.ofReal (1 - r) * X + ENNReal.ofReal r * Y := by
  have hs : 0 ≤ 1 - r := sub_nonneg.mpr hr'
  calc
    _ ≤ ENNReal.ofReal ((1 - r) * max x 0 + r * max y 0) :=
      ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hr))
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (mul_nonneg hs (le_max_right _ _)) (mul_nonneg hr (le_max_right _ _)),
        ENNReal.ofReal_mul hs, ENNReal.ofReal_mul hr, ENNReal.ofReal_max, ENNReal.ofReal_max,
        ENNReal.ofReal_zero]
      have hX : max (ENNReal.ofReal x) 0 = ENNReal.ofReal x := max_eq_left bot_le
      have hY : max (ENNReal.ofReal y) 0 = ENNReal.ofReal y := max_eq_left bot_le
      rw [hX, hY]
      exact add_le_add (mul_le_mul' le_rfl hx) (mul_le_mul' le_rfl hy)

set_option maxHeartbeats 1800000 in
/-- At degree one, the actual two-ended affine moment has a canonical
full-sector cut term at the normal endpoint and the bath cut plus the
one-particle heat return at the anti-normal endpoint. -/
theorem lintegral_coldSmearedProductAffineMoment_singleton_le_canonicalCuts
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ T.val⁻¹)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let r := s / T.val⁻¹
    (∫⁻ z : Configuration (b.withParticles 1),
      ENNReal.ofReal (coldSmearedProductAffineMoment b m 1 a T s (fun i ↦ g (z i)))) ≤
      ENNReal.ofReal (1 - r) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.hardSphere a) T) +
      ENNReal.ofReal r * (((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)) *
        (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
          ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.hardSphere a) T)) := by
  intro A B r
  let P := Configuration (b.withParticles 1)
  let e (z : P) := z 0
  have he := measurePreserving_singletonConfiguration_apply b
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hs'
  obtain ⟨H, hHm, hHb, hHeq⟩ := exists_singletonNormalHeat_measurable_bound b m a T hZB hh hψ hψB g hg
  obtain ⟨K, hKm, hKb, hKeq⟩ :=
    exists_coldSmearedProductAntiNormalMoment_singleton_measurable_bound b m a T hZA hZB hh hψ hψ₀ hψB g hg
  have hK : Measurable (fun z : P ↦ K (e z)) := hKm.comp he.measurable
  have hKb' (z : P) : ENNReal.ofReal (coldSmearedProductAntiNormalMoment b m 1 a T (fun i ↦ g (z i))) ≤
      K (e z) := by
    have hz : (fun i : Fin 1 ↦ g (z i)) = (fun _ ↦ g (e z)) :=
      funext fun i ↦ congrArg (fun j ↦ g (z j)) (Subsingleton.elim i 0)
    rw [hz]
    exact hKb (e z)
  calc
    _ ≤ ∫⁻ z : P, ENNReal.ofReal (1 - r) * H z + ENNReal.ofReal r * K (e z) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (coldSmearedProductAffineMoment b m 1 a T s (fun i ↦ g (z i))) ≤ _
      rw [coldSmearedProductAffineMoment_eq_normal_add_antiNormal]
      exact ofReal_weighted_add_le hr hr' (hHb z) (hKb' z)
    _ = _ := by
      rw [lintegral_add_left (hHm.const_mul _), lintegral_const_mul _ hHm, lintegral_const_mul _ hK,
        hHeq, he.lintegral_comp hKm, hKeq]

set_option maxHeartbeats 1900000 in
/-- The degree-one marked cold path coefficient for an actual bridge
test, with both ends of the affine moment evaluated on the physical
canonical cuts. -/
theorem lintegral_canonicalMarkedColdUnorderedWeight_singleton_le_canonicalCuts
    (b : Box) (m : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2)
    {w : ConfigurationPath 1 b.side → ℝ≥0∞} (hw : Measurable w) (q : ℝ≥0∞)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψB : ∀ x, ψ x ≤ 1)
    (hU : ∀ p, bridgeEndpointKernel (b.withParticles 1) s w p ≤ q * coldSingletonLocalizedHeatTest b h ψ p)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let r := s / T.val⁻¹
    (∫⁻ p, ∑ J ∈ (Finset.univ : Finset (Fin B.particles)).powersetCard 1,
      ∏ i ∈ J, w (MarkedSegment.singleSegment (canonicalMarkedColdArm B T s hs hShort false p) i)
      ∂canonicalMarkedLoopMeasure B (.hardSphere a) T α) ≤ q *
      (ENNReal.ofReal (1 - r) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B 1 (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.hardSphere a) T) +
      ENNReal.ofReal r * (((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction A (.hardSphere a) T)) *
        (freeTorusHeatKernel b.side (h + h) 0 0 * (∫⁻ x, ENNReal.ofReal (ψ x)) +
          ∫⁻ X, ENNReal.ofReal (cutFieldSum A (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw A (.hardSphere a) T))) := by
  intro A B r
  obtain ⟨g, hg, hArc⟩ := exists_lintegral_canonicalMarkedColdUnorderedWeight_le_affineHeatMoment b m 1 a T α
    s hs hShort hw q hh hψ hψB hU hZA hZB
  have hs' : s ≤ T.val⁻¹ := hShort.le.trans (half_le_self (inv_pos.mpr T.property).le)
  have hAffine := lintegral_coldSmearedProductAffineMoment_singleton_le_canonicalCuts b m a T hZA hZB
    hs.le hs' hh hψ hψ₀ hψB g hg
  have hCoeff : (((1 : ℕ).factorial : ℝ≥0∞)⁻¹ * q ^ 1) = q := by simp
  rw [hCoeff] at hArc
  exact hArc.trans (mul_le_mul' le_rfl hAffine)

end
end BoseEinstein
