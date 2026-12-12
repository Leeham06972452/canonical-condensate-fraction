import BoseEinstein.MarkedSegmentRingStringBound
import BoseEinstein.CanonicalMarkedColdHeatMass
import BoseEinstein.CanonicalSubperiodColdScoreMoments
import BoseEinstein.ColdGraphCoefficientAssembly
import BoseEinstein.CanonicalColdSingletonAffineHeat

/-!
# Degree and summation bounds for the cold ring and string expansion

Rescaling an edge kernel rescales the coefficient by exactly the total
number of edges. This gives a geometric rate after the twofold bridge
majorant has absorbed the ring and string sums, even when the bath changes
with the degree.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

theorem kernelPower_const_mul (μ : Measure X) [SFinite μ] {U : X × X → ℝ≥0∞}
    (hU : Measurable U) (c : ℝ≥0∞) (j : ℕ) (p : X × X) :
    kernelPower μ (fun q ↦ c * U q) j p = c ^ (j + 1) * kernelPower μ U j p := by
  induction j generalizing p with
  | zero => simp [kernelPower]
  | succ j ih =>
      change (∫⁻ x, (c * U (p.1, x)) * kernelPower μ (fun q ↦ c * U q) j (x, p.2) ∂μ) =
        c ^ (j + 2) * ∫⁻ x, U (p.1, x) * kernelPower μ U j (x, p.2) ∂μ
      have hM : Measurable (fun x ↦ U (p.1, x) * kernelPower μ U j (x, p.2)) :=
        (hU.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_kernelPower μ hU j).comp (measurable_id.prodMk measurable_const))
      rw [← lintegral_const_mul _ hM]
      apply lintegral_congr
      intro x
      rw [ih, show c ^ (j + 2) = c * c ^ (j + 1) from pow_succ' _ _]
      ac_rfl

private theorem segmentRingProfileWeight_const_mul (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (c : ℝ≥0∞) {k : ℕ}
    (r : Fin k → Fin (k + 1)) :
    segmentRingProfileWeight μ (fun p ↦ c * U p) r =
      c ^ (∑ j, (j.val + 1) * (r j).val) * segmentRingProfileWeight μ U r := by
  have hRing (j : ℕ) : segmentRingActivity μ (fun p ↦ c * U p) j =
      c ^ (j + 1) * segmentRingActivity μ U j := by
    unfold segmentRingActivity
    simp_rw [kernelPower_const_mul μ hU c]
    have hDiag : Measurable (fun x ↦ kernelPower μ U j (x, x)) :=
      (measurable_kernelPower μ hU j).comp (measurable_id.prodMk measurable_id)
    rw [lintegral_const_mul _ hDiag, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  unfold segmentRingProfileWeight
  simp_rw [hRing, mul_pow, ← pow_mul, div_eq_mul_inv, mul_assoc, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]

private theorem segmentStringProfileWeight_const_mul (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (c : ℝ≥0∞) {k s : ℕ}
    {γ : (Fin s → X) × (Fin s → X) → ℝ≥0∞} (hγ : Measurable γ) (l : Fin s → Fin k) :
    segmentStringProfileWeight μ (fun p ↦ c * U p) γ l =
      c ^ (∑ i, ((l i).val + 1)) * segmentStringProfileWeight μ U γ l := by
  have hW : Measurable (fun p : (Fin s → X) × (Fin s → X) ↦
      γ p * (∏ i, kernelPower μ U (l i).val (p.1 i, p.2 i))) :=
    hγ.mul (Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_kernelPower μ hU (l i).val).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))
  unfold segmentStringProfileWeight
  rw [← lintegral_const_mul _ hW]
  apply lintegral_congr
  intro p
  simp_rw [kernelPower_const_mul μ hU c, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- Each ring or string contributes its own power of the edge multiplier,
and the degree constraint makes the total power independent of the profile. -/
theorem segmentRingStringCoefficient_const_mul (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (c : ℝ≥0∞) (a k : ℕ)
    {γ : (s : ℕ) → (Fin s → X) × (Fin s → X) → ℝ≥0∞} (hγ : ∀ s, Measurable (γ s)) :
    segmentRingStringCoefficient μ (fun p ↦ c * U p) a k γ =
      c ^ k * segmentRingStringCoefficient μ U a k γ := by
  classical
  unfold segmentRingStringCoefficient
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  split_ifs with h
  · rw [segmentRingProfileWeight_const_mul μ hU, segmentStringProfileWeight_const_mul μ hU c (hγ s),
      ← congrArg (fun n : ℕ ↦ c ^ n) h, pow_add]
    ac_rfl
  · simp

/-- A family with the same coefficient majorant in every sector has an
explicit uniform tail after omitting the first `n` degrees. -/
theorem tsum_geometricCoefficient_tail_le {ι : Type*} (f : ι → ℕ → ℝ≥0∞) (Y : ℝ)
    (h : ∀ i k, f i k ≤ ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y))
    (i : ι) (n : ℕ) :
    (∑' k : ℕ, f i (n + k)) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ n * ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  calc
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + k) * ENNReal.ofReal (Real.exp Y) :=
      ENNReal.tsum_le_tsum fun k ↦ h i (n + k)
    _ = _ := by
      simp_rw [pow_add, mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm (ENNReal.ofReal (Real.exp Y))]
      rw [show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = ENNReal.ofReal 2 by norm_num]

/-- The physical localized heat kernel at half the admissible activity
has geometric degree coefficients, with the cut Laplace input taken at
the doubled string row cost. The same bound can be used in every bath
sector with a common `A`, `M`, and `E`. -/
theorem coldLocalizedHeatRingStringCoefficient_le_geometric
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (γ : (s : ℕ) → ((Fin s → Torus b.side) × (Fin s → Torus b.side)) → ℝ≥0∞)
    (hγ : ∀ s, Measurable (γ s))
    (g : (s : ℕ) → (Fin s → Torus b.side) → ℝ≥0∞) (hg : ∀ s, Measurable (g s))
    (hdiag : ∀ s x y, γ s (x, y) ≤ (2 : ℝ≥0∞)⁻¹ * g s x + (2 : ℝ≥0∞)⁻¹ * g s y)
    (hfactorial : ∀ (s : ℕ) (F : (Fin s → Torus b.side) → ℝ≥0∞), Measurable F →
      (∫⁻ x, g s x * F x ∂Measure.pi (fun _ : Fin s ↦ volume)) =
        ∫⁻ x, (∑ e : Fin s ↪ Fin b.particles, F (x ∘ e)) ∂canonicalCutLaw b v T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {θ M A E : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hKernel : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    {ρ : ℝ≥0∞} (hCut : ρ *
      (∫⁻ x, ENNReal.ofReal (Real.exp ((2 * θ) *
        cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) x)) ∂canonicalCutLaw b v T) ≤
          ENNReal.ofReal (Real.exp E)) :
    let U : Torus b.side × Torus b.side → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (θ / 2) * ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    ρ * segmentRingStringCoefficient volume U b.particles k γ ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (θ * M * A + 2 * (θ * M) * (θ * A) + E)) := by
  intro U
  let K : Torus b.side × Torus b.side → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
  let V : Torus b.side × Torus b.side → ℝ≥0∞ := fun p ↦ ENNReal.ofReal θ * K p
  let φ : Torus b.side → ℝ := Real.sqrt ∘ ψ
  have hφ : Measurable φ := Real.continuous_sqrt.measurable.comp hψ
  have hφ₀ (x : Torus b.side) : 0 ≤ φ x := Real.sqrt_nonneg _
  have hφB (x : Torus b.side) : φ x ≤ 1 := by
    simpa only [φ, Function.comp_apply, Real.sqrt_one] using Real.sqrt_le_sqrt (hψB x)
  have hK : Measurable K := by
    exact (((hφ.comp measurable_fst).mul
      (measurable_freeTorusHeatKernel b.side (h + h)).ennreal_toReal).mul
        (hφ.comp measurable_snd)).ennreal_ofReal
  have hV : Measurable V := measurable_const.mul hK
  have hφE (x : Torus b.side) : ENNReal.ofReal (φ x) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hφB x)
  have hPoint (p : Torus b.side × Torus b.side) : V p ≤
      ENNReal.ofReal (θ * M) * ENNReal.ofReal (φ p.1) := by
    change ENNReal.ofReal θ * ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2) ≤ _
    rw [ofReal_coldLocalizedHeatKernel b.side hh, ENNReal.ofReal_mul hθ₀]
    calc
      _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (φ p.1) * ENNReal.ofReal M * 1) := by
        exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (hKernel _ _)) (hφE p.2))
      _ = _ := by rw [mul_one]; ac_rfl
  have hMax (p : Torus b.side × Torus b.side) : V p ≤ ENNReal.ofReal (θ * M) :=
    (hPoint p).trans (mul_le_of_le_one_right' (hφE p.1))
  have hTrace : (∫⁻ x, V (x, x)) ≤ ENNReal.ofReal (θ * M * A) := by
    refine (lintegral_mono fun x ↦ hPoint (x, x)).trans ?_
    rw [lintegral_const_mul _ hφ.ennreal_ofReal, ENNReal.ofReal_mul (mul_nonneg hθ₀ hM)]
    exact mul_le_mul' le_rfl hMass
  have hRow (x : Torus b.side) : (∫⁻ y, V (x, y)) ≤ ENNReal.ofReal (θ * φ x) := by
    change (∫⁻ y, ENNReal.ofReal θ * K (x, y)) ≤ _
    have hR : Measurable (fun y ↦ K (x, y)) := hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hR, ENNReal.ofReal_mul hθ₀]
    exact mul_le_mul' le_rfl (lintegral_coldLocalizedHeatKernel_row_le b.side hh ψ hψB x)
  have hCol (y : Torus b.side) : (∫⁻ x, V (x, y)) ≤ ENNReal.ofReal (θ * φ y) := by
    change (∫⁻ x, ENNReal.ofReal θ * K (x, y)) ≤ _
    have hC : Measurable (fun x ↦ K (x, y)) := hK.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hC, ENNReal.ofReal_mul hθ₀]
    exact mul_le_mul' le_rfl (lintegral_coldLocalizedHeatKernel_col_le b.side hh ψ hψB y)
  have hU : U = fun p ↦ (2 : ℝ≥0∞)⁻¹ * V p := by
    have hTwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    funext p
    dsimp only [U, V, K]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), hTwo, div_eq_mul_inv]
    ac_rfl
  rw [hU, segmentRingStringCoefficient_const_mul volume hV _ _ _ hγ, mul_left_comm]
  exact weightedCanonicalSegmentRingStringCoefficient_le_exp b v T k hV γ hγ g hg hdiag hfactorial
    φ hφ hφ₀ hθ₀ (by positivity) (mul_nonneg hθ₀ hM) hA hMax hTrace hMass hRow hCol
    (fun x ↦ (mul_le_of_le_one_right hθ₀ (hφB x)).trans hθ) hCut

end

end BoseEinstein.MarkedSegment

namespace BoseEinstein

open OAI.HardSphere Set
open scoped ENNReal Classical

/-- The finite physical score coefficient extends by zero to every
degree greater than the number of particles. -/
theorem canonicalColdUnorderedScoreCoefficient_eq_zero_of_particles_lt
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2) {k : ℕ}
    (hk : b.particles < k) (F : ConfigurationPath 1 b.side → ℝ) :
    canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F = 0 := by
  have hEmpty : (Finset.univ : Finset (Fin b.particles)).powersetCard k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hle := Finset.card_le_card hsub
    simp only [hcard, Finset.card_univ, Fintype.card_fin] at hle
    exact hk.not_ge hle
  simp [canonicalColdUnorderedScoreCoefficient, hEmpty]

open MeasureTheory

noncomputable section

open private exists_normalHeat_smearedNorm_measurable_bound
  measurable_coldOrderedPositionWeight coldOrderedPositionWeight_relabel from BoseEinstein.CanonicalColdNormalHeat
open private ofReal_tsum_div_le from BoseEinstein.CanonicalColdSingletonAntiHeat

set_option maxHeartbeats 2400000 in
/-- The normal Gibbs endpoint has a measurable majorant at every degree,
whose exact integral is the canonical ordered position factorial moment. -/
theorem exists_coldSmearedProductNormalMoment_measurable_bound
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let B := b.withParticles (m + k)
    ∃ H : Configuration (b.withParticles k) → ℝ≥0∞, Measurable H ∧
      (∀ z, ENNReal.ofReal (coldSmearedProductNormalMoment b m k a T (fun i ↦ g (z i))) ≤ H z) ∧
      (∫⁻ z, H z) = ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
        ∂canonicalCutLaw B (.hardSphere a) T := by
  intro B
  let P := Configuration (b.withParticles k)
  let J := HardSphereEigenIndex B a
  let : Countable J := countable_hardSphereEigenIndex B a
  let W := boltzmannWeight (hardSphereEigenenergy B a) T
  let Z := ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)
  let G := coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x))
  choose U hUm hUb hUeq using fun j : J ↦ exists_normalHeat_smearedNorm_measurable_bound b m k a hh hψ hψB g hg j
  have hU (j : J) : Measurable (fun z : P ↦ ENNReal.ofReal (W j) * U j z) := (hUm j).const_mul _
  have hSum : Measurable (fun z : P ↦ ∑' j : J, ENNReal.ofReal (W j) * U j z) := Measurable.tsum hU
  refine ⟨fun z ↦ Z⁻¹ * (∑' j : J, ENNReal.ofReal (W j) * U j z), hSum.const_mul _, ?_, ?_⟩
  · intro z
    let N (j : J) := ‖hardSphereSmearedAnnihilationProduct b a.val m k
      (fun i ↦ g (z i)) (hardSphereEigenbasis B a j)‖ ^ 2
    change ENNReal.ofReal ((∑' j : J, W j * N j) / interactionPartitionFunction B (.hardSphere a) T) ≤ _
    refine (ofReal_tsum_div_le hZ (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
      (fun j ↦ sq_nonneg _)).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hUb j z))
  · have hG : Measurable G :=
      measurable_coldOrderedPositionWeight B k (Real.continuous_sqrt.measurable.comp hψ)
    have hG₀ (x) : 0 ≤ G x := Finset.sum_nonneg fun e _ ↦ Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
    have hGB (x) : G x ≤ (Fintype.card (Fin k ↪ Fin B.particles) : ℝ) := by
      change (∑ e : Fin k ↪ Fin B.particles, ∏ i, Real.sqrt (ψ (x (e i)))) ≤ _
      calc
        _ ≤ ∑ _ : Fin k ↪ Fin B.particles, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦
          Finset.prod_le_one₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ by
            simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hψB (x (e i))))
        _ = _ := by simp
    have hDiag := canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace B a T hZ hG hG₀ hGB
      (coldOrderedPositionWeight_relabel B k _)
    have hEq : (∑' j : J, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z)) =
        Z * (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw B (.hardSphere a) T) :=
      (tsum_congr fun j ↦ congrArg (ENNReal.ofReal (W j) * ·) (hUeq j)).trans hDiag.symm
    rw [lintegral_const_mul _ hSum, lintegral_tsum (fun j ↦ (hU j).aemeasurable)]
    change Z⁻¹ * (∑' j : J, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) = _
    rw [show (∑' j : J, ∫⁻ z : P, ENNReal.ofReal (W j) * U j z) =
        ∑' j : J, ENNReal.ofReal (W j) * (∫⁻ z : P, U j z) from
      tsum_congr fun j ↦ lintegral_const_mul _ (hUm j)]
    rw [hEq, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

/-- At degree `k`, the normal position term is one nonnegative coefficient
of the cut product at doubled activity. -/
theorem scaled_coldOrderedPositionWeight_le_canonicalCutLaplace
    (b : Box) (v : Interaction) (T : Temperature) {φ : Torus b.side → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) {θ : ℝ} (hθ : 0 ≤ θ)
    {k : ℕ} (hk : k ≤ b.particles) :
    (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k *
      (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight b k φ X) ∂canonicalCutLaw b v T) ≤
        ∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b φ X)) ∂canonicalCutLaw b v T := by
  let W (X : Configuration b) (i : Fin b.particles) := ENNReal.ofReal (θ * φ (X i))
  have hG : Measurable (fun X ↦ ENNReal.ofReal (coldOrderedPositionWeight b k φ X)) :=
    (measurable_coldOrderedPositionWeight b k hφ).ennreal_ofReal
  rw [← lintegral_const_mul _ hG]
  apply lintegral_mono
  intro X
  have hCoeff :
      (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k *
          ENNReal.ofReal (coldOrderedPositionWeight b k φ X) =
        ∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard k, ∏ i ∈ s, W X i := by
    have hProd (e : Fin k ↪ Fin b.particles) :
        (∏ i, W X (e i)) = ENNReal.ofReal θ ^ k * ENNReal.ofReal (∏ i, φ (X (e i))) := by
      simp only [W, ENNReal.ofReal_mul hθ, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hφ₀ (X (e i)))]
    rw [MarkedSegment.sum_unorderedWeight_eq_factorial (W X) k]
    simp only [hProd, ← Finset.mul_sum, ← mul_assoc]
    rw [coldOrderedPositionWeight, ENNReal.ofReal_sum_of_nonneg
      (fun e _ ↦ Finset.prod_nonneg fun i _ ↦ hφ₀ (X (e i)))]
  change (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k *
    ENNReal.ofReal (coldOrderedPositionWeight b k φ X) ≤ ENNReal.ofReal (Real.exp (θ * cutFieldSum b φ X))
  rw [hCoeff]
  have hAll := MarkedSegment.sum_unorderedWeight_eq_prod (W X)
  rw [Fintype.card_fin] at hAll
  calc
    _ ≤ ∑ j ∈ Finset.range (b.particles + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard j, ∏ i ∈ s, W X i :=
      Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    _ = ∏ i, (1 + W X i) := hAll
    _ ≤ _ := by
      simpa only [W, cutFieldSum, Finset.mul_sum] using
        MarkedSegment.prod_one_add_ofReal_le_exp_sum (fun i ↦ θ * φ (X i))
          (fun i ↦ mul_nonneg hθ (hφ₀ (X i)))

open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat

set_option maxHeartbeats 2200000 in
/-- The actual mixed strip coefficient is bounded by its normal cut
moment and the cold bath's graph coefficient. Both endpoints use the
full-sector partition denominator in the unshifted interpolation. -/
theorem lintegral_coldSmearedProductAffineMoment_le_coldGraph
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + k)) (.hardSphere a) T)
    {r : ℝ} (hr : 0 ≤ r) (hShort : r ≤ T.val⁻¹)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    (g : Torus b.side → ColdTorusL2 b.side)
    (hg : ∀ z, g z =ᵐ[volume] fun x ↦ (coldLocalizedHeatFeature b.side h ψ x z : ℂ)) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    let τ := r / T.val⁻¹
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    (∫⁻ z : Configuration (b.withParticles k),
      ENNReal.ofReal (coldSmearedProductAffineMoment b m k a T r (fun i ↦ g (z i)))) ≤
      ENNReal.ofReal (1 - τ) *
        (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
          ∂canonicalCutLaw B (.hardSphere a) T) +
        ENNReal.ofReal τ * ((ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
          coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity A a T)) := by
  intro A B τ U
  obtain ⟨N, hNm, hNb, hNe⟩ :=
    exists_coldSmearedProductNormalMoment_measurable_bound b m k a T hZ hh hψ hψB g hg
  obtain ⟨G, hGm, hGb, hGe⟩ :=
    exists_coldSmearedProductAntiNormalMoment_measurable_bound_graph b m k a T hZ hh hψ hψB g hg
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hτ : 0 ≤ τ := div_nonneg hr hβ.le
  have hτ₁ : τ ≤ 1 := (div_le_one₀ hβ).mpr hShort
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 - τ) * N z + ENNReal.ofReal τ * G z := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (coldSmearedProductAffineMoment b m k a T r (fun i ↦ g (z i))) ≤
        ENNReal.ofReal (1 - τ) * N z + ENNReal.ofReal τ * G z
      rw [coldSmearedProductAffineMoment_eq_normal_add_antiNormal]
      exact ofReal_weighted_add_le hτ hτ₁ (hNb z) (hGb z)
    _ ≤ _ := by
      have hNN : Measurable (fun z ↦ ENNReal.ofReal (1 - τ) * N z) := hNm.const_mul _
      rw [lintegral_add_left hNN, lintegral_const_mul _ hNm, lintegral_const_mul _ hGm, hNe]
      exact add_le_add le_rfl (mul_le_mul' le_rfl hGe)

set_option maxHeartbeats 2400000 in
/-- A bridge test at half activity has the manuscript's geometric rate
for its actual physical coefficient. The anti-normal hypothesis concerns
the unnormalized bath graph at doubled activity. The normal endpoint is
discharged directly by the full-sector cut Laplace transform. -/
theorem canonicalColdUnorderedScoreCoefficient_le_geometric_of_coldGraph
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hBridge : ∀ p, bridgeEndpointKernel (b.withParticles 1) r
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
        ENNReal.ofReal (θ / 2) * coldSingletonLocalizedHeatTest b h ψ p)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hBath : ∀ k ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T)
    (Y : ℝ)
    (hCut : (∫⁻ X, ENNReal.ofReal (Real.exp (θ *
       cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X)) ∂canonicalCutLaw b (.hardSphere a) T) ≤
         ENNReal.ofReal (Real.exp Y))
    (hGraph : ∀ k ≤ b.particles,
      let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
      (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k *
        ((ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
          coldGraphDiagonalCoefficient b (b.particles - k) k U
            (coldGraphBathSpectralDensity (b.withParticles (b.particles - k)) a T)) ≤
              ENNReal.ofReal (Real.exp Y))
    (k : ℕ) :
    canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y) := by
  classical
  by_cases hk : k ≤ b.particles
  · let m := b.particles - k
    let B := b.withParticles (m + k)
    let U (p : Torus b.side × Torus b.side) := ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    let τ := r / T.val⁻¹
    let Fk := (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ ^ k
    let H := ENNReal.ofReal (Real.exp Y)
    have hN : m + k = b.particles := Nat.sub_add_cancel hk
    have hB : B = b := by simp only [B, hN]
    have hZB : 0 < interactionPartitionFunction B (.hardSphere a) T := hB ▸ hZ
    have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
    have hSr : r ≤ T.val⁻¹ := hShort.le.trans (half_lt_self hβ).le
    have hτ₀ : 0 ≤ τ := div_nonneg hr.le hβ.le
    have hτ₁ : τ ≤ 1 := (div_le_one₀ hβ).mpr hSr
    have hSum : ENNReal.ofReal (1 - τ) + ENNReal.ofReal τ = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ₁) hτ₀, sub_add_cancel, ENNReal.ofReal_one]
    obtain ⟨g, hg, hFUpper⟩ :=
      exists_canonicalColdUnorderedScoreCoefficient_le_affineHeatMoment b m k a T α r hr hShort hF
        (ENNReal.ofReal (θ / 2)) hh hψ hψB hBridge (hBath k hk) hZB
    have hCoeff := hFUpper.trans (mul_le_mul' le_rfl
      (lintegral_coldSmearedProductAffineMoment_le_coldGraph b m k a T hZB hr.le hSr hh hψ hψB g hg))
    have hEq :
        canonicalColdUnorderedScoreCoefficient B a T α r hr hShort k F =
          canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F := by
      dsimp only [B]
      rw [hN]
    rw [hEq] at hCoeff
    let N := ∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight B k (fun x ↦ Real.sqrt (ψ x)) X)
      ∂canonicalCutLaw B (.hardSphere a) T
    let G := (ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T))⁻¹ *
      coldGraphDiagonalCoefficient b m k U (coldGraphBathSpectralDensity (b.withParticles m) a T)
    have hNormalAt (n : ℕ) (hn : n = b.particles) :
        Fk * (∫⁻ X, ENNReal.ofReal (coldOrderedPositionWeight (b.withParticles n) k
          (fun x ↦ Real.sqrt (ψ x)) X) ∂canonicalCutLaw (b.withParticles n) (.hardSphere a) T) ≤ H := by
      subst n
      exact (scaled_coldOrderedPositionWeight_le_canonicalCutLaplace b (.hardSphere a) T
        (Real.continuous_sqrt.measurable.comp hψ) (fun _ ↦ Real.sqrt_nonneg _) hθ hk).trans hCut
    have hNormal : Fk * N ≤ H := hNormalAt _ hN
    have hAnti : Fk * G ≤ H := by
      dsimp only [Fk, G, H]
      rw [hB]
      exact hGraph k hk
    have hHalf : ENNReal.ofReal (θ / 2) = ((2 : ℝ≥0∞)⁻¹) * ENNReal.ofReal θ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, mul_comm]
      norm_num
    change _ ≤ ((k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (θ / 2) ^ k) *
      (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) at hCoeff
    have hComb : Fk * (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G) ≤ H := by
      calc
        _ = ENNReal.ofReal (1 - τ) * (Fk * N) + ENNReal.ofReal τ * (Fk * G) := by
          rw [mul_add, mul_left_comm Fk, mul_left_comm Fk]
        _ ≤ ENNReal.ofReal (1 - τ) * H + ENNReal.ofReal τ * H :=
          add_le_add (mul_le_mul' le_rfl hNormal) (mul_le_mul' le_rfl hAnti)
        _ = _ := by rw [← add_mul, hSum, one_mul]
    refine hCoeff.trans ?_
    calc
      _ = ((2 : ℝ≥0∞)⁻¹) ^ k * (Fk * (ENNReal.ofReal (1 - τ) * N + ENNReal.ofReal τ * G)) := by
        rw [hHalf, mul_pow]
        unfold Fk
        ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl hComb
  · rw [canonicalColdUnorderedScoreCoefficient_eq_zero_of_particles_lt b a T α r hr hShort
      (lt_of_not_ge hk) F]
    exact zero_le

/-- The physical marked score coefficient has geometric decay from the
full-sector cut bound and the weighted bath cut bounds in every degree. -/
theorem canonicalColdUnorderedScoreCoefficient_le_geometric
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F)
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (hψB : ∀ x, ψ x ≤ 1)
    {θ M A E_N E_A : ℝ} (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hBridge : ∀ p, bridgeEndpointKernel (b.withParticles 1) r
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) p ≤
        ENNReal.ofReal (θ / 2) * coldSingletonLocalizedHeatTest b h ψ p)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hBath : ∀ k ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles (b.particles - k)) (.hardSphere a) T)
    (hCutN : (∫⁻ X, ENNReal.ofReal (Real.exp (θ * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
       ∂canonicalCutLaw b (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_N))
    (hCutA : ∀ k ≤ b.particles,
      let B := b.withParticles (b.particles - k)
      ((ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
        ENNReal.ofReal (interactionPartitionFunction B (.hardSphere a) T)) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
          ∂canonicalCutLaw B (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_A))
    (k : ℕ) :
    canonicalColdUnorderedScoreCoefficient b a T α r hr hShort k F ≤
      ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp (max E_N (θ * M * A + 2 * (θ * M) * (θ * A) + E_A))) := by
  let R := θ * M * A + 2 * (θ * M) * (θ * A)
  let Y := max E_N (R + E_A)
  have hNorm : ENNReal.ofReal (Real.exp E_N) ≤ ENNReal.ofReal (Real.exp Y) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_left _ _))
  refine canonicalColdUnorderedScoreCoefficient_le_geometric_of_coldGraph b a T α r hr hShort
    hF hh hψ hψB hθ hBridge hZ hBath Y (hCutN.trans hNorm) ?_ k
  intro l hl U
  let m := b.particles - l
  have hB : b.withParticles (m + l) = b := by simp [m, Nat.sub_add_cancel hl]
  have hCut := hCutA l hl
  have hCut' : ((ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + l)) (.hardSphere a) T))⁻¹ *
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)) *
      (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ) * cutFieldSum (b.withParticles m) (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw (b.withParticles m) (.hardSphere a) T) ≤ ENNReal.ofReal (Real.exp E_A) := by
    rw [hB]
    exact hCut
  have hBound := coldGraphSpectralHeatCoefficient_le_exp b m l a T (hBath l hl) hh hψ hψB
    hθ hθSmall hM hA hHeat hMass hCut'
  dsimp only at hBound
  rw [hB] at hBound
  exact hBound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_right _ _)))

end

end BoseEinstein
