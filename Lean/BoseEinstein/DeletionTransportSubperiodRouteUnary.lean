import BoseEinstein.DeletionTransportSubperiodRouteArmBounds
import BoseEinstein.DeletionTransportCanonicalRetainedBase
import BoseEinstein.DeletionTransportEdgeTarget
import BoseEinstein.DeletionTransportAcceptedEdgeTilts

/-! # Bounded physical unary and edge densities for subperiod routes -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
local notation "rec" => canonicalSubperiodArmRecord b F
local notation "density" => canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "paired" => canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "arm" => canonicalSubperiodRouteArm b F
local notation "anchor" => canonicalSubperiodRouteArmAnchor b τ σ F

/-- The exact input unary of the retained Gibbs law is normalized before
the common fixed mask is applied. -/
def canonicalSubperiodRouteUnary (e : Obs) (i : Live) : Torus b.side → ℝ :=
  deletionNormalizedDensity volume (fun x ↦ (paired e i x).toReal)

set_option maxHeartbeats 1200000 in
/-- The subperiod bath produces uniform scaled Gaussian bounds for the
actual incoming and outgoing arm factors, with bath constants fixed
before the duration interval. -/
theorem exists_uniform_canonicalSubperiodRouteArm_scaleBounds_fixedBath :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞), 0 < c₀ ∧ M₀ < ∞ ∧
      ∀ {a₀ b₀ : ℝ}, 0 < a₀ → 0 < b₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
        (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : CanonicalSubperiodLift b), ∀ {period timeScale}, SubperiodRouteBathBounds b v t radius regularity clearance visitorCap
        period timeScale c₀ M₀ →
      a₀ * radius ^ 2 ≤ t → t ≤ b₀ * radius ^ 2 → t ≤ b.side.val ^ 2 →
      ∀ (e : SubperiodFrozenMarkExterior b F),
        SubperiodObservedFrozenPins (canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap)
          τ σ F (canonicalSubperiodArmRecord b F (e, 0)) →
      ∀ (i : {i : Fin b.particles // i ∉ F}) (d : Fin 2) (x₀ : Torus b.side),
        canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline
          fill e i x₀ ≠ 0 →
        (∀ x, canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
          clearance anchorCap visitorCap baseline fill (canonicalSubperiodRouteArm b F i d) (e, x) ≤ ENNReal.ofReal (C / radius ^ 3)) ∧
        ∀ x ∈ canonicalSubperiodFixedAllowed b F clearance e,
          torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i d) x ≤ 4 * radius →
          ENNReal.ofReal (c / radius ^ 3) ≤ canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
          clearance anchorCap visitorCap baseline fill (canonicalSubperiodRouteArm b F i d) (e, x) := by
  obtain ⟨c₀, M₀, hc₀, hM₀, hHalf⟩ := exists_uniform_canonicalSubperiodRouteArmHalfFree
  refine ⟨c₀, M₀, hc₀, hM₀, ?_⟩
  intro a₀ b₀ ha hb
  obtain ⟨c, C, hc, hC, hScale⟩ := exists_deletionArmKernel_scale_bounds ha hb (by norm_num : 0 < (1 / 2 : ℝ))
  refine ⟨c, C, hc, hC, ?_⟩
  intro b v t ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill
    period timeScale hBud htLo htHi htSize e hPins i d x₀ h₀
  let iArm := canonicalSubperiodRouteArm b F i d
  let a := canonicalSubperiodRouteArmAnchor b τ σ F e i d
  let K := canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill iArm
  refine hScale b.side hBud.radius_pos htLo htHi htSize a
    (canonicalSubperiodFixedAllowed b F clearance e) (fun x ↦ K (e, x))
    (fun x ↦ canonicalSubperiodRecordedArmDensity_le_free b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill iArm e x) ?_
  intro x hx hNear
  obtain ⟨z, _, hz, hFree⟩ := exists_deletionArmDirectGaussian_lift_le b.side t a x
  refine ⟨z, hz.le, ?_⟩
  have hInv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num [one_div]
  rw [hInv, mul_comm]
  exact (mul_le_mul' hFree le_rfl).trans (hHalf b v ht τ σ F radius regularity clearance anchorCap visitorCap
    baseline fill hBud e hPins i d x₀ x h₀ hx hNear)

/-- The subperiod bath produces uniform scaled Gaussian bounds for the
actual incoming and outgoing arm factors. -/
theorem exists_uniform_canonicalSubperiodRouteArm_scaleBounds {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞) (c C : ℝ), 0 < c₀ ∧ M₀ < ∞ ∧ 0 < c ∧ 0 < C ∧
      ∀ (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
        (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
        (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
        (fill : CanonicalSubperiodLift b), ∀ {period timeScale}, SubperiodRouteBathBounds b v t radius regularity clearance visitorCap
        period timeScale c₀ M₀ →
      a₀ * radius ^ 2 ≤ t → t ≤ b₀ * radius ^ 2 → t ≤ b.side.val ^ 2 →
      ∀ (e : SubperiodFrozenMarkExterior b F),
        SubperiodObservedFrozenPins (canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap)
          τ σ F (canonicalSubperiodArmRecord b F (e, 0)) →
      ∀ (i : {i : Fin b.particles // i ∉ F}) (d : Fin 2) (x₀ : Torus b.side),
        canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline
          fill e i x₀ ≠ 0 →
        (∀ x, canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
          clearance anchorCap visitorCap baseline fill (canonicalSubperiodRouteArm b F i d) (e, x) ≤ ENNReal.ofReal (C / radius ^ 3)) ∧
        ∀ x ∈ canonicalSubperiodFixedAllowed b F clearance e,
          torusDistance b.side (canonicalSubperiodRouteArmAnchor b τ σ F e i d) x ≤ 4 * radius →
          ENNReal.ofReal (c / radius ^ 3) ≤ canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity
          clearance anchorCap visitorCap baseline fill (canonicalSubperiodRouteArm b F i d) (e, x) := by
  obtain ⟨c₀, M₀, hc₀, hM₀, h⟩ := exists_uniform_canonicalSubperiodRouteArm_scaleBounds_fixedBath
  obtain ⟨c, C, hc, hC, hScale⟩ := h ha hb
  exact ⟨c₀, M₀, c, C, hc₀, hM₀, hc, hC, hScale⟩

theorem exists_canonicalSubperiodRouteArm_scaleBounds {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) :
    ∃ (c₀ : ℝ) (M₀ : ℝ≥0∞) (c C : ℝ), 0 < c₀ ∧ M₀ < ∞ ∧ 0 < c ∧ 0 < C ∧
      ∀ {period timeScale}, SubperiodRouteBathBounds b v t radius regularity clearance visitorCap
        period timeScale c₀ M₀ →
      a₀ * radius ^ 2 ≤ t → t ≤ b₀ * radius ^ 2 → t ≤ b.side.val ^ 2 →
      ∀ (e : Obs), SubperiodObservedFrozenPins D τ σ F (rec (e, 0)) →
      ∀ (i : Live) (d : Fin 2) (x₀ : Torus b.side), paired e i x₀ ≠ 0 →
        (∀ x, density (arm i d) (e, x) ≤ ENNReal.ofReal (C / radius ^ 3)) ∧
        ∀ x ∈ canonicalSubperiodFixedAllowed b F clearance e,
          torusDistance b.side (anchor e i d) x ≤ 4 * radius →
          ENNReal.ofReal (c / radius ^ 3) ≤ density (arm i d) (e, x) := by
  obtain ⟨c₀, M₀, c, C, hc₀, hM₀, hc, hC, h⟩ := exists_uniform_canonicalSubperiodRouteArm_scaleBounds ha hb
  exact ⟨c₀, M₀, c, C, hc₀, hM₀, hc, hC, h b v ht τ σ F radius regularity clearance anchorCap visitorCap baseline fill⟩
set_option maxHeartbeats 1500000 in
/-- The raw paired density normalized before the fixed mask has a
positive partition, the same global upper bound as the masked density,
and a uniform lower bound on allowed home and neighboring positions. -/
theorem canonicalSubperiodRouteUnary_bounds {m : ℕ} (hm : 0 < m)
    (hRadius : radius = torusMeshWidth b.side m)
    (e : Obs) (i : Live) (home : Child m)
    (hHome : anchor e i 0 ∈ torusMeshCell b.side home)
    (hRetained : torusDistance b.side (anchor e i 0) (anchor e i 1) ≤ radius)
    {K : Type*} (fixed : Finset K) (center : K → Torus b.side)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hAllowed : deletionRetainedFixedAllowed b.side fixed center clearance ⊆
      canonicalSubperiodFixedAllowed b F clearance e)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hUpper : ∀ d x, density (arm i d) (e, x) ≤ ENNReal.ofReal (C / radius ^ 3))
    (hLower : ∀ d x, x ∈ canonicalSubperiodFixedAllowed b F clearance e →
      torusDistance b.side (anchor e i d) x ≤ 4 * radius →
      ENNReal.ofReal (c / radius ^ 3) ≤ density (arm i d) (e, x))
    {dExt : ℕ} (hCount : (fixed.filter fun k ↦
      torusDistance b.side (anchor e i 0) (center k) ≤ 7 * radius).card ≤ dExt)
    (hSmall : (dExt : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2) :
    let f := canonicalSubperiodRouteUnary b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i
    let G := deletionRetainedUnaryDensityConstant c C
    0 < (∫ x, (paired e i x).toReal) ∧
      Measurable f ∧ Integrable f volume ∧ (∫ x, f x) = 1 ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ G / radius ^ 3) ∧
      (∀ x ∈ deletionRetainedFixedAllowed b.side fixed center clearance,
        torusDistance b.side (anchor e i 0) x ≤ 4 * radius →
        torusDistance b.side (anchor e i 1) x ≤ 4 * radius → G⁻¹ / radius ^ 3 ≤ f x) ∧
      (∀ x, f x ≠ 0 → torusDistance b.side (anchor e i 0) x ≤ 6 * radius) := by
  intro f G
  let μ := (volume : Measure (Torus b.side))
  let w (x : Torus b.side) := (paired e i x).toReal
  let K₀ (_ : Unit) (x : Torus b.side) := density (arm i 0) (e, x)
  let K₁ (_ : Unit) (x : Torus b.side) := density (arm i 1) (e, x)
  let allowed := deletionRetainedFixedAllowed b.side fixed center clearance
  let A := deletionTorusExclusionBall b.side (anchor e i 0) (6 * radius)
  let Z := ∫ x, w x ∂μ
  let W := (C / radius ^ 3) ^ 2
  let B := (c / radius ^ 3) ^ 2
  have hr : 0 < radius := by
    rw [hRadius]
    exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hw₀ (x : Torus b.side) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hwEq (x : Torus b.side) : w x = (K₀ () x).toReal * (K₁ () x).toReal := by
    simp only [w, canonicalSubperiodPairedArmFactor, Fin.prod_univ_two, ENNReal.toReal_mul]
    rfl
  have hMeas (d : Fin 2) : Measurable (fun x ↦ density (arm i d) (e, x)) :=
    (measurable_canonicalSubperiodRecordedArmDensity b v ht τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill (arm i d)).comp measurable_prodMk_left
  have hwM : Measurable w := by
    rw [show w = (fun x ↦ (K₀ () x).toReal * (K₁ () x).toReal) from funext hwEq]
    exact (hMeas 0).ennreal_toReal.mul (hMeas 1).ennreal_toReal
  have hSupp (x : Torus b.side) (hx : w x ≠ 0) : x ∈ A :=
    (canonicalSubperiodRouteAnchor_support b v ht τ σ F radius regularity clearance anchorCap visitorCap
      baseline fill e x i (fun h ↦ hx (by rw [show w x = (paired e i x).toReal from rfl, h, ENNReal.toReal_zero]))).1
  have hwU (x : Torus b.side) : w x ≤ W := by
    rw [hwEq, show W = (C / radius ^ 3) * (C / radius ^ 3) from pow_two _]
    have h (d : Fin 2) : (density (arm i d) (e, x)).toReal ≤ C / radius ^ 3 := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper d x)
      rwa [ENNReal.toReal_ofReal (by positivity)] at hh
    exact mul_le_mul (h 0) (h 1) ENNReal.toReal_nonneg (by positivity)
  have hwL (x : Torus b.side) (hx : x ∈ allowed)
      (h0 : torusDistance b.side (anchor e i 0) x ≤ 4 * radius)
      (h1 : torusDistance b.side (anchor e i 1) x ≤ 4 * radius) : B ≤ w x := by
    rw [hwEq, show B = (c / radius ^ 3) * (c / radius ^ 3) from pow_two _]
    have h (d : Fin 2) (hd : torusDistance b.side (anchor e i d) x ≤ 4 * radius) :
        c / radius ^ 3 ≤ (density (arm i d) (e, x)).toReal := by
      have hh := ENNReal.toReal_mono ((hUpper d x).trans_lt ENNReal.ofReal_lt_top).ne
        (hLower d x (hAllowed hx) hd)
      rwa [ENNReal.toReal_ofReal (by positivity)] at hh
    exact mul_le_mul (h 0 h0) (h 1 h1) (by positivity) ENNReal.toReal_nonneg
  have hwI : Integrable w μ := (integrable_const W).mono' hwM.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw₀ x)]; exact hwU x)
  have hZL : (c ^ 2 / 2) / radius ^ 3 ≤ Z := by
    let cell := torusMeshCell b.side home ∩ allowed
    have hCell : MeasurableSet cell := (measurableSet_torusMeshCell b.side home).inter
      (measurableSet_deletionRetainedFixedAllowed b.side fixed center clearance)
    have hVol : radius ^ 3 / 2 ≤ μ.real cell := by
      rw [hRadius] at hsr hCount hSmall ⊢
      exact volume_torusMeshCell_inter_deletionRetainedFixedAllowed_ge b.side hm home hHome
        fixed center hs hsr hCount hSmall
    calc
      _ = B * (radius ^ 3 / 2) := by dsimp only [B]; field_simp
      _ ≤ B * μ.real cell := mul_le_mul_of_nonneg_left hVol (sq_nonneg _)
      _ = ∫ x, cell.indicator (fun _ ↦ B) x ∂μ := by rw [integral_indicator_const _ hCell, smul_eq_mul, mul_comm]
      _ ≤ Z := by
        apply integral_mono ((integrable_const B).indicator hCell) hwI
        intro x
        by_cases hx : x ∈ cell
        · rw [indicator_of_mem hx]
          have hNear := retainedAnchors_distance_le_of_mem_home_or_face b.side hm hHome hx.1
            (Or.inl rfl) (hRadius ▸ hRetained)
          rw [← hRadius] at hNear
          exact hwL x hx.2 hNear.1 hNear.2
        · rw [indicator_of_notMem hx]
          exact hw₀ x
  have hZU : Z ≤ (864 * Real.pi * C ^ 2) / radius ^ 3 := by
    have hA := measurableSet_deletionTorusExclusionBall b.side (anchor e i 0) (6 * radius)
    calc
      Z ≤ ∫ x, A.indicator (fun _ ↦ W) x ∂μ := by
        apply integral_mono hwI ((integrable_const W).indicator hA)
        intro x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          exact hwU x
        · rw [indicator_of_notMem hx]
          exact le_of_eq (not_not.mp (fun h ↦ hx (hSupp x h)))
      _ = W * μ.real A := by rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      _ ≤ W * (4 * Real.pi * (6 * radius) ^ 3) := mul_le_mul_of_nonneg_left
        (volume_deletionTorusExclusionBall_le b.side (anchor e i 0) (by positivity)) (sq_nonneg _)
      _ = _ := by dsimp only [W]; field_simp; ring
  have hPos : 0 < Z := (by positivity : 0 < (c ^ 2 / 2) / radius ^ 3).trans_le hZL
  have hG₁ : 2 * C ^ 2 / c ^ 2 ≤ G := le_max_left .. 
  have hG₂ : 864 * Real.pi * C ^ 2 / c ^ 2 ≤ G := le_max_right ..
  refine ⟨hPos, hwM.div_const _, hwI.div_const _, deletionNormalizedDensity_integral hPos.ne', ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (hw₀ x) hPos.le, ?_⟩
    change w x / Z ≤ _
    calc
      _ ≤ W / Z := div_le_div_of_nonneg_right (hwU x) hPos.le
      _ ≤ W / ((c ^ 2 / 2) / radius ^ 3) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hZL
      _ = (2 * C ^ 2 / c ^ 2) / radius ^ 3 := by dsimp only [W]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hG₁ (by positivity)
  · intro x hx h0 h1
    change _ ≤ w x / Z
    calc
      _ ≤ ((864 * Real.pi * C ^ 2 / c ^ 2)⁻¹) / radius ^ 3 :=
        div_le_div_of_nonneg_right (inv_anti₀ (by positivity) hG₂) (by positivity)
      _ = B / ((864 * Real.pi * C ^ 2) / radius ^ 3) := by dsimp only [B]; field_simp [Real.pi_ne_zero]
      _ ≤ B / Z := div_le_div_of_nonneg_left (sq_nonneg _) hPos hZU
      _ ≤ _ := div_le_div_of_nonneg_right (hwL x hx h0 h1) hPos.le
  · intro x hx
    exact hSupp x (fun he ↦ hx (by simp only [f, canonicalSubperiodRouteUnary, deletionNormalizedDensity,
      ← show w x = (paired e i x).toReal from rfl, he, zero_div]))

/-- Fixed phase-zero exclusions for the retained Gibbs section. The
exposed marks are read from the original live array. -/
def canonicalSubperiodRouteFixedAllowed (e : Obs) (R : Finset Live) (u : Live → Torus b.side) :
    Set (Torus b.side) :=
  deletionRetainedFixedAllowed b.side (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
    (Sum.elim (fun k : F ↦ e.1.2 k) (fun j ↦ u j.val)) clearance

/-- The target of a directed edge is uniform over the part of its source
cell outside the physical fixed exclusions shared by the two labels. -/
def canonicalSubperiodRouteEdgeTarget (e : Obs) (R : Finset Live) (u : Live → Torus b.side)
    {m : ℕ} (cell : Child m) : Torus b.side → ℝ :=
  deletionEdgeTargetDensity b.side cell (canonicalSubperiodRouteFixedAllowed b F clearance e R u)
    (canonicalSubperiodRouteFixedAllowed b F clearance e R u)

set_option maxHeartbeats 580000 in
/-- On a retained closed Gibbs environment with physical arm bounds,
the actual pre-mask unaries and the normalized common edge targets
have the bounds used for Changes 1 and 2. A single cap controls the
common fixed mask, so the two incident labels do not pay twice for it. -/
theorem canonicalSubperiodRouteEnvironment_bounds
    {m : ℕ} (hm : 0 < m) (hRadius : radius = torusMeshWidth b.side m)
    (e : Obs) (u : Live → Torus b.side) (hu : ∀ i, paired e i (u i) ≠ 0)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := t) F e)
    (R : Finset Live) (home : R → Child m)
    (hHome : ∀ i, anchor e i.val 0 ∈ torusMeshCell b.side (home i))
    (hRetained : ∀ i : R, torusDistance b.side (anchor e i.val 0) (anchor e i.val 1) ≤ radius)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hSmall : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hUpper : ∀ (i : R) d x, density (arm i.val d) (e, x) ≤ ENNReal.ofReal (C / radius ^ 3))
    (hLower : ∀ (i : R) d x, x ∈ canonicalSubperiodFixedAllowed b F clearance e →
      torusDistance b.side (anchor e i.val d) x ≤ 4 * radius →
      ENNReal.ofReal (c / radius ^ 3) ≤ density (arm i.val d) (e, x)) :
    let f (i : R) := canonicalSubperiodRouteUnary b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e i.val
    let G := deletionRetainedUnaryDensityConstant c C
    let M := max G 2 / radius ^ 3
    let ratio := max 1 (2 * G)
    (∀ i : R, 0 < ∫ x, (paired e i.val x).toReal) ∧
    DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i) ∧
    (∀ i x, f i x ≠ 0 → torusDistance b.side (anchor e i.val 0) x ≤ 6 * radius) ∧
    1 ≤ ratio ∧
    ∀ (i j : R), (periodicGrid m).Adj (home i) (home j) →
      let g := canonicalSubperiodRouteEdgeTarget b F clearance e R u (home i)
      Measurable g ∧ (∫ x, g x) = 1 ∧ (∀ x, 0 ≤ g x ∧ g x ≤ M) ∧
        (∀ x, g x ≤ ratio * f i x ∧ g x ≤ ratio * f j x) ∧
        (∀ x, g x ≠ 0 → x ∈ torusMeshCell b.side (home i) ∩
          canonicalSubperiodRouteFixedAllowed b F clearance e R u) := by
  intro f G M ratio
  let J := F ⊕ {i // i ∉ R}
  let fixed : Finset J := Finset.univ
  let center : J → Torus b.side := Sum.elim (fun k : F ↦ e.1.2 k) (fun j ↦ u j.val)
  let allowed := deletionRetainedFixedAllowed b.side fixed center clearance
  let labels : J ↪ (F ⊕ Live) := (Function.Embedding.refl F).sumMap ⟨Subtype.val, Subtype.val_injective⟩
  have hr : 0 < radius := by
    rw [hRadius]
    exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hG : 0 < G := lt_max_of_lt_left (by positivity : 0 < 2 * C ^ 2 / c ^ 2)
  have hAllowed : allowed ⊆ canonicalSubperiodFixedAllowed b F clearance e := by
    rw [canonicalSubperiodFixedAllowed_eq_routeMask]
    intro x hx
    change x ∉ ⋃ k ∈ fixed, deletionTorusExclusionBall b.side (center k) clearance at hx
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at hx ⊢
    rintro ⟨k, _, hk⟩
    exact hx ⟨Sum.inl k, Finset.mem_univ _, hk⟩
  have hCount (i : R) : (fixed.filter fun k ↦
      torusDistance b.side (anchor e i.val 0) (center k) ≤ 7 * radius).card ≤ visitorCap + anchorCap := by
    refine (Finset.card_le_card_of_injOn labels (t :=
      (Finset.univ : Finset (F ⊕ Live)).filter fun k ↦
        torusDistance b.side (anchor e i.val 0) (Sum.elim (fun k : F ↦ e.1.2 k) u k) ≤ 7 * radius)
      ?_ labels.injective.injOn).trans ?_
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      apply Finset.mem_filter.mpr
      cases k
      · exact ⟨Finset.mem_univ _, h⟩
      · exact ⟨Finset.mem_univ _, h⟩
    · exact card_canonicalSubperiodRouteCenters_le b v ht τ σ F radius regularity clearance anchorCap
        visitorCap baseline fill e hPins u hu i.val hr
  have hF (i : R) := canonicalSubperiodRouteUnary_bounds b v ht τ σ F radius regularity clearance anchorCap
    visitorCap baseline fill hm hRadius e i.val (home i) (hHome i) (hRetained i)
    fixed center hs hsr hAllowed hc hC (hUpper i) (hLower i) (hCount i) hSmall
  refine ⟨fun i ↦ (hF i).1, ⟨fun i _ ↦ (hF i).2.1, fun i _ ↦ (hF i).2.2.2.1,
    fun i _ x ↦ ((hF i).2.2.2.2.1 x).1, fun i _ ↦ ?_⟩, fun i ↦ (hF i).2.2.2.2.2.2,
    le_max_left _ _, ?_⟩
  · exact ae_of_all _ fun x ↦ ((hF i).2.2.2.2.1 x).2.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro i j hij g
    have hCellLoss :
        (volume : Measure (Torus b.side)).real (torusMeshCell b.side (home i) \ (allowed ∩ allowed)) ≤
          torusMeshWidth b.side m ^ 3 / 2 := by
      rw [Set.inter_self]
      have hFull := volume_torusMeshCell b.side hm (home i)
      have hVolume : (volume : Measure (Torus b.side)).real (torusMeshCell b.side (home i)) =
          torusMeshWidth b.side m ^ 3 := by
        rw [measureReal_def, hFull, ENNReal.toReal_ofReal (by rw [← hRadius]; positivity)]
      have hKeep : torusMeshWidth b.side m ^ 3 / 2 ≤
          (volume : Measure (Torus b.side)).real (torusMeshCell b.side (home i) ∩ allowed) := by
        have hc := hCount i
        rw [hRadius] at hsr hc hSmall
        exact volume_torusMeshCell_inter_deletionRetainedFixedAllowed_ge b.side hm (home i) (hHome i)
          fixed center hs hsr hc hSmall
      have hAdd := measureReal_inter_add_sdiff
        (μ := (volume : Measure (Torus b.side))) (s := torusMeshCell b.side (home i))
        (measurableSet_deletionRetainedFixedAllowed b.side fixed center clearance)
      linarith only [hAdd, hKeep, hVolume]
    have hA := measurableSet_deletionRetainedFixedAllowed b.side fixed center clearance
    obtain ⟨_, hMeas, _, hNorm, hNonneg, hCap, hSupp⟩ :=
      deletionEdgeTargetDensity_bounds b.side hm (home i) hA hA hCellLoss
    have hCap' (x : Torus b.side) : g x ≤ 2 / radius ^ 3 := by
      rw [hRadius]
      exact hCap x
    have hDom (k : R) (hk : home k = home i ∨ (periodicGrid m).Adj (home k) (home i))
        (x : Torus b.side) : g x ≤ ratio * f k x := by
      by_cases hx : g x = 0
      · rw [hx]
        exact mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) ((hF k).2.2.2.2.1 x).1
      · have h := hSupp x hx
        have hRet := hRetained k
        rw [hRadius] at hRet
        have hReach := retainedAnchors_distance_le_of_mem_home_or_face b.side hm (hHome k) h.1.1 hk hRet
        rw [← hRadius] at hReach
        have hl := (hF k).2.2.2.2.2.1 x h.1.2 hReach.1 hReach.2
        calc
          _ ≤ 2 / radius ^ 3 := hCap' x
          _ = (2 * G) * (G⁻¹ / radius ^ 3) := by rw [← mul_div_assoc, mul_assoc, mul_inv_cancel₀ hG.ne', mul_one]
          _ ≤ (2 * G) * f k x := mul_le_mul_of_nonneg_left hl (by positivity)
          _ ≤ ratio * f k x := mul_le_mul_of_nonneg_right (le_max_right _ _) ((hF k).2.2.2.2.1 x).1
    exact ⟨hMeas, hNorm, fun x ↦ ⟨hNonneg x, (hCap' x).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩,
      fun x ↦ ⟨hDom i (Or.inl rfl) x, hDom j (Or.inr hij.symm) x⟩, fun x hx ↦ (hSupp x hx).1⟩

end
end BoseEinstein


