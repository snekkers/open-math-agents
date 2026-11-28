import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive measure for the product of the gamma factors of a totally odd
character. Its Mellin moments and the moments of a nonnegative Dirichlet
majorant are computed directly, using Gaussian integration and Tonelli. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace SawinMellinAux

/-- The Mellin moment of a measure on the positive real axis. -/
noncomputable def moment (ν : Measure ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ s) ∂ν

private theorem measurable_power (s : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (x ^ s)) := by fun_prop

private noncomputable def halfGaussian : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (2 * Real.exp (-x ^ 2))

private theorem halfGaussian_ae_pos : ∀ᵐ x ∂halfGaussian, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem halfGaussian_moment {s : ℝ} (hs : -1 < s) :
    moment halfGaussian s = ENNReal.ofReal (Real.Gamma ((s + 1) / 2)) := by
  have hi : IntegrableOn (fun x : ℝ => 2 * (x ^ s * Real.exp (-x ^ 2))) (Ioi 0) := by
    change Integrable (fun x : ℝ => 2 * (x ^ s * Real.exp (-x ^ 2)))
      (volume.restrict (Ioi (0 : ℝ)))
    simpa only [neg_mul, one_mul] using (integrableOn_rpow_mul_exp_neg_mul_sq
      (b := 1) zero_lt_one hs).const_mul 2
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ => 2 * (x ^ s * Real.exp (-x ^ 2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
  rw [moment, halfGaussian, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (measurable_power s)]
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (2 * (x ^ s * Real.exp (-x ^ 2))) := by
      congr 1
      ext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = ENNReal.ofReal (∫ x in Ioi (0 : ℝ), 2 * (x ^ s * Real.exp (-x ^ 2))) :=
      (ofReal_integral_eq_lintegral_ofReal hi hpos).symm
    _ = _ := by
      rw [integral_const_mul]
      simp_rw [← Real.rpow_two]
      rw [integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2) hs]
      ring_nf

private instance : IsFiniteMeasure halfGaussian where
  measure_univ_lt_top := by
    have h := halfGaussian_moment (s := 0) (by norm_num)
    have hm : moment halfGaussian 0 < ∞ := h.trans_lt ENNReal.ofReal_lt_top
    simpa [moment, Real.rpow_zero] using hm

private noncomputable def mulPushforward (μ ν : Measure ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1 * p.2) (μ.prod ν)

private theorem mulPushforward_ae_pos {μ ν : Measure ℝ} [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x) : ∀ᵐ x ∂mulPushforward μ ν, 0 < x := by
  rw [mulPushforward, ae_map_iff (by fun_prop) measurableSet_Ioi]
  apply (Measure.ae_prod_iff_ae_ae (by
    exact (show Measurable (fun p : ℝ × ℝ => p.1 * p.2) from by fun_prop)
      measurableSet_Ioi)).2
  filter_upwards [hμ] with x hx
  filter_upwards [hν] with y hy
  exact mul_pos hx hy

private theorem mulPushforward_moment {μ ν : Measure ℝ} [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x) (s : ℝ) :
    moment (mulPushforward μ ν) s = moment μ s * moment ν s := by
  rw [moment, mulPushforward, lintegral_map (measurable_power s) (by fun_prop)]
  calc
    _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ s) * ENNReal.ofReal (p.2 ^ s) ∂μ.prod ν := by
      apply lintegral_congr_ae
      have hp : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, 0 < p.1 ∧ 0 < p.2 := by
        apply (Measure.ae_prod_iff_ae_ae (by
          exact (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi))).2
        filter_upwards [hμ] with x hx
        filter_upwards [hν] with y hy
        exact ⟨hx, hy⟩
      filter_upwards [hp] with p hp
      rw [Real.mul_rpow hp.1.le hp.2.le, ENNReal.ofReal_mul (Real.rpow_nonneg hp.1.le _)]
    _ = _ := lintegral_prod_mul (measurable_power s).aemeasurable (measurable_power s).aemeasurable

/-- Multiplicative convolution of `d` copies of the positive half-Gaussian. -/
noncomputable def gammaKernel : ℕ → FiniteMeasure ℝ
  | 0 => ⟨Measure.dirac 1, inferInstance⟩
  | d + 1 =>
    ⟨mulPushforward (gammaKernel d : Measure ℝ) halfGaussian,
      ((gammaKernel d : Measure ℝ).prod halfGaussian).isFiniteMeasure_map _⟩

theorem gammaKernel_ae_pos (d : ℕ) : ∀ᵐ x ∂(gammaKernel d : Measure ℝ), 0 < x := by
  induction d with
  | zero =>
    change ∀ᵐ x ∂Measure.dirac (1 : ℝ), 0 < x
    exact (ae_dirac_iff measurableSet_Ioi).2 zero_lt_one
  | succ d ih => exact mulPushforward_ae_pos ih halfGaussian_ae_pos

/-- The real Mellin moment of the `d`-fold gamma kernel. -/
theorem gammaKernel_moment (d : ℕ) {s : ℝ} (hs : -1 < s) :
    moment (gammaKernel d : Measure ℝ) s = ENNReal.ofReal (Real.Gamma ((s + 1) / 2) ^ d) := by
  induction d with
  | zero => simp [moment, gammaKernel, lintegral_dirac]
  | succ d ih =>
    change moment (mulPushforward (gammaKernel d : Measure ℝ) halfGaussian) s = _
    rw [mulPushforward_moment (gammaKernel_ae_pos d) halfGaussian_ae_pos, ih,
      halfGaussian_moment hs, pow_succ, ENNReal.ofReal_mul]
    exact pow_nonneg (Real.Gamma_pos_of_pos (by linarith)).le _

private theorem moment_map_mul {ν : Measure ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hν : ∀ᵐ x ∂ν, 0 < x) (s : ℝ) :
    moment (Measure.map (fun x => c * x) ν) s = ENNReal.ofReal (c ^ s) * moment ν s := by
  rw [moment, lintegral_map (measurable_power s) (by fun_prop), moment,
    ← lintegral_const_mul _ (measurable_power s)]
  apply lintegral_congr_ae
  filter_upwards [hν] with x hx
  rw [Real.mul_rpow hc hx.le, ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]

/-- The positive measure associated with nonnegative Dirichlet coefficients.
Index `n` represents the Dirichlet index `n + 1`. -/
noncomputable def dirichletMajorant (d : ℕ) (A : ℝ) (b : ℕ → ℝ≥0∞) : Measure ℝ :=
  Measure.sum fun n => b n • Measure.map (fun x => (A / ((n : ℝ) + 1)) * x)
    (gammaKernel d : Measure ℝ)

/-- Tonelli's theorem factors the majorant's moment into its Dirichlet series
and its product of real gamma factors. The identity uses nonnegative integrals
and therefore also holds before finiteness of the series has been established. -/
theorem dirichletMajorant_moment (d : ℕ) {A : ℝ} (hA : 0 ≤ A) (b : ℕ → ℝ≥0∞)
    {s : ℝ} (hs : -1 < s) :
    moment (dirichletMajorant d A b) s =
      (∑' n : ℕ, b n * ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ s)) *
        ENNReal.ofReal (Real.Gamma ((s + 1) / 2) ^ d) := by
  have hscale (n : ℕ) :
      moment (Measure.map (fun x => (A / ((n : ℝ) + 1)) * x) (gammaKernel d : Measure ℝ)) s =
        ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ s) * moment (gammaKernel d : Measure ℝ) s :=
    moment_map_mul (div_nonneg hA (by positivity)) (gammaKernel_ae_pos d) s
  calc
    _ = ∑' n : ℕ, b n * moment (Measure.map (fun x => (A / ((n : ℝ) + 1)) * x)
        (gammaKernel d : Measure ℝ)) s := by
      simp only [dirichletMajorant, moment, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by simp_rw [hscale, gammaKernel_moment d hs, ← mul_assoc, ENNReal.tsum_mul_right]

/-- Multiplication by a nonnegative kernel preserves absolute domination of
Dirichlet coefficients, provided that the scalar majorant is summable. -/
theorem norm_tsum_weighted_le {a : ℕ → ℂ} {b k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n)
    (hab : ∀ n, ‖a n‖ ≤ b n) (hb : Summable fun n => k n * b n) :
    ‖∑' n : ℕ, (k n : ℂ) * a n‖ ≤ ∑' n : ℕ, k n * b n := by
  have hterm (n : ℕ) : ‖(k n : ℂ) * a n‖ ≤ k n * b n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk n)]
    exact mul_le_mul_of_nonneg_left (hab n) (hk n)
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg ((k n : ℂ) * a n)) hterm hb
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hb)

private theorem mulPushforward_absContinuous {μ ν : Measure ℝ} [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ν ≪ volume) : mulPushforward μ ν ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h0
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  rw [mulPushforward, Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hz : (fun x => ν (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' s)))
      =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hμ] with x hx
    apply hν
    change volume ((x * ·) ⁻¹' s) = 0
    rw [Real.volume_preimage_mul_left hx.ne', h0, mul_zero]
  rw [lintegral_congr_ae hz, lintegral_zero]

/-- In positive degree the gamma measure has a Lebesgue density. -/
theorem gammaKernel_absContinuous {d : ℕ} (hd : 0 < d) :
    (gammaKernel d : Measure ℝ) ≪ volume := by
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ d =>
    exact mulPushforward_absContinuous (gammaKernel_ae_pos d)
      ((withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict)

/-- A nonnegative Lebesgue density for the product of the gamma factors. -/
noncomputable def gammaDensity (d : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ((gammaKernel d : Measure ℝ).rnDeriv volume) x

/-- The product of gamma factors is the Mellin moment of an actual
nonnegative density in positive degree. -/
theorem gammaDensity_moment {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : -1 < s) :
    (∫⁻ x : ℝ, gammaDensity d x * ENNReal.ofReal (x ^ s)) =
      ENNReal.ofReal (Real.Gamma ((s + 1) / 2) ^ d) := by
  have hm : Measurable (gammaDensity d) := Measure.measurable_rnDeriv _ _
  change (∫⁻ x, (gammaDensity d * fun y => ENNReal.ofReal (y ^ s)) x) = _
  rw [← lintegral_withDensity_eq_lintegral_mul volume hm (measurable_power s)]
  change moment (volume.withDensity ((gammaKernel d : Measure ℝ).rnDeriv volume)) s = _
  rw [Measure.withDensity_rnDeriv_eq _ _ (gammaKernel_absContinuous hd)]
  exact gammaKernel_moment d hs

private theorem scale_absContinuous {ν : Measure ℝ} (hν : ν ≪ volume) {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun x => c * x) ν ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h0
  rw [Measure.map_apply (by fun_prop) hs]
  apply hν
  rw [Real.volume_preimage_mul_left hc, h0, mul_zero]

/-- A density for the gamma measure after rescaling its argument by `c`. -/
noncomputable def scaledGammaDensity (d : ℕ) (c x : ℝ) : ℝ≥0∞ :=
  ((Measure.map (fun y => c * y) (gammaKernel d : Measure ℝ)).rnDeriv volume) x

/-- The nonnegative series of rescaled densities associated with Dirichlet
coefficients. Each density is relative to ordinary Lebesgue measure. -/
noncomputable def dirichletMajorantDensity (d : ℕ) (A : ℝ) (b : ℕ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, b n * scaledGammaDensity d (A / ((n : ℝ) + 1)) x

private theorem measurable_majorantTerm (d : ℕ) (A : ℝ) (b : ℕ → ℝ≥0∞) (n : ℕ) :
    Measurable (fun x => b n * scaledGammaDensity d (A / ((n : ℝ) + 1)) x) :=
  measurable_const.mul (Measure.measurable_rnDeriv _ _)

private theorem measurable_majorantDensity (d : ℕ) (A : ℝ) (b : ℕ → ℝ≥0∞) :
    Measurable (dirichletMajorantDensity d A b) :=
  Measurable.tsum (measurable_majorantTerm d A b)

/-- The majorant is represented by the sum of its nonnegative densities. -/
theorem dirichletMajorant_eq_withDensity {d : ℕ} (hd : 0 < d) {A : ℝ} (hA : 0 < A)
    (b : ℕ → ℝ≥0∞) :
    volume.withDensity (dirichletMajorantDensity d A b) = dirichletMajorant d A b := by
  change volume.withDensity (fun x => ∑' n : ℕ, b n * scaledGammaDensity d (A / ((n : ℝ) + 1)) x) = _
  rw [show (fun x => ∑' n : ℕ, b n * scaledGammaDensity d (A / ((n : ℝ) + 1)) x) =
    ∑' n : ℕ, fun x => b n * scaledGammaDensity d (A / ((n : ℝ) + 1)) x from by
      funext x
      exact (ENNReal.tsum_apply (f := fun (n : ℕ) (y : ℝ) =>
        b n * scaledGammaDensity d (A / ((n : ℝ) + 1)) y) (x := x)).symm]
  rw [withDensity_tsum (measurable_majorantTerm d A b), dirichletMajorant]
  congr 1
  funext n
  let c := A / ((n : ℝ) + 1)
  let ν := Measure.map (fun x => c * x) (gammaKernel d : Measure ℝ)
  have hc : c ≠ 0 := (div_pos hA (by positivity)).ne'
  have : IsFiniteMeasure ν := (gammaKernel d : Measure ℝ).isFiniteMeasure_map _
  change volume.withDensity (b n • ν.rnDeriv volume) = b n • ν
  rw [withDensity_smul _ (Measure.measurable_rnDeriv _ _),
    Measure.withDensity_rnDeriv_eq _ _ (scale_absContinuous (gammaKernel_absContinuous hd) hc)]

/-- A finite Dirichlet moment gives almost-everywhere finiteness of the
pointwise density majorant on the positive real axis. -/
theorem dirichletMajorantDensity_ae_lt_top {d : ℕ} (hd : 0 < d) {A : ℝ} (hA : 0 < A)
    (b : ℕ → ℝ≥0∞) {s : ℝ} (hs : -1 < s)
    (hb : (∑' n : ℕ, b n * ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ s)) ≠ ∞) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), dirichletMajorantDensity d A b x < ∞ := by
  let B := dirichletMajorantDensity d A b
  have hm : Measurable B := measurable_majorantDensity d A b
  have hMoment : moment (dirichletMajorant d A b) s ≠ ∞ := by
    rw [dirichletMajorant_moment d hA.le b hs]
    exact ENNReal.mul_ne_top hb ENNReal.ofReal_ne_top
  have hIntegral : (∫⁻ x, (B * fun y => ENNReal.ofReal (y ^ s)) x) ≠ ∞ := by
    rw [← lintegral_withDensity_eq_lintegral_mul volume hm (measurable_power s)]
    change moment (volume.withDensity (dirichletMajorantDensity d A b)) s ≠ ∞
    rwa [dirichletMajorant_eq_withDensity hd hA]
  have hFinite : ∀ᵐ x ∂volume, B x * ENNReal.ofReal (x ^ s) < ∞ :=
    ae_lt_top (hm.mul (measurable_power s)) hIntegral
  filter_upwards [(Measure.absolutelyContinuous_restrict (μ := volume) (s := Ioi (0 : ℝ))).ae_le hFinite,
    ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx hxpos
  exact ENNReal.lt_top_of_mul_ne_top_left hx.ne (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxpos _)).ne'

/-- If the nonnegative Dirichlet moment is finite, the real-valued kernel
series for complex coefficients is dominated almost everywhere by the density
built from their nonnegative majorants. -/
theorem ae_norm_tsum_scaledGammaDensity_le {d : ℕ} (hd : 0 < d) {A : ℝ} (hA : 0 < A)
    (a : ℕ → ℂ) (b : ℕ → ℝ) (hab : ∀ n, ‖a n‖ ≤ b n) {s : ℝ} (hs : -1 < s)
    (hb : (∑' n : ℕ, ENNReal.ofReal (b n) * ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ s)) ≠ ∞) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ‖∑' n : ℕ, ((scaledGammaDensity d (A / ((n : ℝ) + 1)) x).toReal : ℂ) * a n‖ ≤
        (dirichletMajorantDensity d A (fun n => ENNReal.ofReal (b n)) x).toReal := by
  filter_upwards [dirichletMajorantDensity_ae_lt_top hd hA (fun n => ENNReal.ofReal (b n)) hs hb]
    with x hx
  let q (n : ℕ) := ENNReal.ofReal (b n) * scaledGammaDensity d (A / ((n : ℝ) + 1)) x
  let k (n : ℕ) := (scaledGammaDensity d (A / ((n : ℝ) + 1)) x).toReal
  have hsum : (∑' n, q n) ≠ ∞ := hx.ne
  have hq (n : ℕ) : (q n).toReal = k n * b n := by
    change (ENNReal.ofReal (b n) * scaledGammaDensity d (A / ((n : ℝ) + 1)) x).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg _).trans (hab n)), mul_comm]
  have hSummable : Summable fun n => k n * b n := by
    simpa only [hq] using ENNReal.summable_toReal hsum
  change ‖∑' n, (k n : ℂ) * a n‖ ≤ (∑' n, q n).toReal
  calc
    _ ≤ ∑' n, k n * b n := norm_tsum_weighted_le (fun _ => ENNReal.toReal_nonneg) hab hSummable
    _ = _ := by
      rw [ENNReal.tsum_toReal_eq (fun n => (ENNReal.lt_top_of_tsum_ne_top hsum n).ne)]
      simp_rw [hq]

/-- The normalization of the nonnegative gamma kernel for the Mellin
integral with weight `x^(s-1) dx` used in the Hecke argument. -/
theorem gammaDensity_mellin {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : -1 < s) :
    (∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal x * gammaDensity d x) * ENNReal.ofReal (x ^ (s - 1))) =
      ENNReal.ofReal (Real.Gamma ((s + 1) / 2) ^ d) := by
  have hm : Measurable (gammaDensity d) := Measure.measurable_rnDeriv _ _
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), (gammaDensity d * fun y => ENNReal.ofReal (y ^ s)) x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
      rw [Pi.mul_apply, ← show s - 1 + 1 = s by ring, Real.rpow_add_one hx.ne',
        ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
      simp only [sub_add_cancel]
      ac_rfl
    _ = _ := by
      rw [← lintegral_withDensity_eq_lintegral_mul _ hm (measurable_power s)]
      change moment ((volume.restrict (Ioi (0 : ℝ))).withDensity
        ((gammaKernel d : Measure ℝ).rnDeriv volume)) s = _
      rw [← restrict_withDensity measurableSet_Ioi,
        Measure.withDensity_rnDeriv_eq _ _ (gammaKernel_absContinuous hd),
        Measure.restrict_eq_self_of_ae_mem (s := Ioi (0 : ℝ)) (gammaKernel_ae_pos d)]
      exact gammaKernel_moment d hs

private theorem measurable_cpow_real (s : ℂ) : Measurable (fun x : ℝ => (x : ℂ) ^ s) := by
  simp only [Complex.cpow_def]
  exact Measurable.ite ((measurableSet_singleton (0 : ℂ)).preimage Complex.measurable_ofReal)
    measurable_const
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.measurable_ofReal).mul_const s))

private theorem halfGaussian_cpow_integral {s : ℂ} (hs : -1 < s.re) :
    (∫ x, (x : ℂ) ^ s ∂halfGaussian) = Complex.Gamma ((s + 1) / 2) := by
  have harg : 0 < ((s + 1) / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
      Complex.add_re, Complex.one_re]
    linarith
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ => (Real.exp (-y) : ℂ) * (y : ℂ) ^ ((s + 1) / 2 - 1))
    (p := 2) (by norm_num : (0 : ℝ) < 2)
  rw [halfGaussian, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Complex.Gamma_eq_integral harg, Complex.GammaIntegral, ← hsub]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := hx
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hpow :
      ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ ((s + 1) / 2 - 1) = (x : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_mul_ofReal_nonneg hxpos.le]
    congr 1
    push_cast
    ring
  have hxpow : (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s := by
    simpa only [Complex.cpow_one, show (1 : ℂ) + (s - 1) = s by ring] using
      (Complex.cpow_add 1 (s - 1) hxne).symm
  change (ENNReal.ofReal (2 * Real.exp (-x ^ 2))).toReal • (x : ℂ) ^ s =
    (2 * x ^ ((2 : ℝ) - 1)) • ((Real.exp (-(x ^ (2 : ℝ))) : ℂ) *
      ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ ((s + 1) / 2 - 1))
  rw [hpow, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.real_smul]
  push_cast
  rw [← hxpow]
  ring

private theorem integral_cpow_mulPushforward {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x) (s : ℂ) :
    (∫ x, (x : ℂ) ^ s ∂mulPushforward μ ν) =
      (∫ x, (x : ℂ) ^ s ∂μ) * ∫ x, (x : ℂ) ^ s ∂ν := by
  rw [mulPushforward, integral_map (by fun_prop)
    (measurable_cpow_real s).aestronglyMeasurable, ← integral_prod_mul]
  apply integral_congr_ae
  have hpos : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, 0 < p.1 ∧ 0 < p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi))).2
    filter_upwards [hμ] with x hx
    filter_upwards [hν] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hpos] with p hp
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp.1.le hp.2.le]

/-- The complex moment of the gamma measure is the full complex gamma factor. -/
theorem gammaKernel_cpow_integral (d : ℕ) {s : ℂ} (hs : -1 < s.re) :
    (∫ x, (x : ℂ) ^ s ∂(gammaKernel d : Measure ℝ)) =
      Complex.Gamma ((s + 1) / 2) ^ d := by
  induction d with
  | zero =>
    change (∫ x, (x : ℂ) ^ s ∂Measure.dirac (1 : ℝ)) = _
    rw [integral_dirac]
    simp
  | succ d ih =>
    change (∫ x, (x : ℂ) ^ s ∂mulPushforward (gammaKernel d : Measure ℝ) halfGaussian) = _
    rw [integral_cpow_mulPushforward (gammaKernel_ae_pos d) halfGaussian_ae_pos,
      ih, halfGaussian_cpow_integral hs, pow_succ]

private theorem gammaKernel_integrable_cpow (d : ℕ) {s : ℂ} (hs : -1 < s.re) :
    Integrable (fun x : ℝ => (x : ℂ) ^ s) (gammaKernel d : Measure ℝ) := by
  refine ⟨(measurable_cpow_real s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc
    _ = moment (gammaKernel d : Measure ℝ) s.re := by
      apply lintegral_congr_ae
      filter_upwards [gammaKernel_ae_pos d] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    _ < ∞ := (gammaKernel_moment d hs).trans_lt ENNReal.ofReal_lt_top

private theorem rnDeriv_hasMellin {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν ≪ volume) (hpos : ∀ᵐ x ∂ν, 0 < x) {s : ℂ}
    (hint : Integrable (fun x : ℝ => (x : ℂ) ^ s) ν) :
    HasMellin (fun x : ℝ => (x : ℂ) * (((ν.rnDeriv volume) x).toReal : ℂ))
      s (∫ x, (x : ℂ) ^ s ∂ν) := by
  have hrestrict : ν.restrict (Ioi 0) = ν :=
    Measure.restrict_eq_self_of_ae_mem (s := Ioi (0 : ℝ)) hpos
  have hdensity : (volume.restrict (Ioi 0)).withDensity (ν.rnDeriv volume) = ν := by
    rw [← restrict_withDensity measurableSet_Ioi, Measure.withDensity_rnDeriv_eq _ _ hν, hrestrict]
  have hmeas := Measure.measurable_rnDeriv ν volume
  have hfinite := ae_restrict_of_ae (s := Ioi (0 : ℝ)) (Measure.rnDeriv_lt_top ν volume)
  have heq : (fun x : ℝ => (x : ℂ) ^ (s - 1) •
        ((x : ℂ) * (((ν.rnDeriv volume) x).toReal : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ => ((ν.rnDeriv volume) x).toReal • (x : ℂ) ^ s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have hxpow : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
      simpa only [Complex.cpow_one, sub_add_cancel] using
        (Complex.cpow_add (s - 1) 1 (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))).symm
    rw [smul_eq_mul, Complex.real_smul, ← mul_assoc, hxpow, mul_comm]
  refine ⟨?_, ?_⟩
  · change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
    rw [integrable_congr heq, ← integrable_withDensity_iff_integrable_smul' hmeas hfinite, hdensity]
    exact hint
  · rw [mellin, integral_congr_ae heq, ← integral_withDensity_eq_integral_toReal_smul hmeas hfinite,
      hdensity]

/-- The Mellin transform of the normalized positive gamma density on `-1 < Re(s)`. -/
theorem gammaDensity_hasMellin {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : -1 < s.re) :
    HasMellin (fun x : ℝ => (x : ℂ) * ((gammaDensity d x).toReal : ℂ))
      s (Complex.Gamma ((s + 1) / 2) ^ d) := by
  rw [← gammaKernel_cpow_integral d hs]
  exact rnDeriv_hasMellin (gammaKernel_absContinuous hd) (gammaKernel_ae_pos d)
    (gammaKernel_integrable_cpow d hs)

/-- Scaling the gamma measure by a positive constant contributes its complex
power to the Mellin transform of the normalized density. -/
theorem scaledGammaDensity_hasMellin {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    {s : ℂ} (hs : -1 < s.re) :
    HasMellin (fun x : ℝ => (x : ℂ) * ((scaledGammaDensity d c x).toReal : ℂ))
      s ((c : ℂ) ^ s * Complex.Gamma ((s + 1) / 2) ^ d) := by
  let μ := (gammaKernel d : Measure ℝ)
  let ν := Measure.map (fun x : ℝ => c * x) μ
  let _ : IsFiniteMeasure ν := μ.isFiniteMeasure_map _
  have hmap : Measurable (fun x : ℝ => c * x) := by fun_prop
  have hpos : ∀ᵐ x ∂ν, 0 < x := by
    change ∀ᵐ x ∂Measure.map (fun x : ℝ => c * x) μ, 0 < x
    rw [ae_map_iff hmap.aemeasurable measurableSet_Ioi]
    exact (gammaKernel_ae_pos d).mono fun x hx => mul_pos hc hx
  have heq : (fun x : ℝ => (↑(c * x) : ℂ) ^ s) =ᵐ[μ]
      fun x : ℝ => (c : ℂ) ^ s * (x : ℂ) ^ s := by
    filter_upwards [gammaKernel_ae_pos d] with x hx
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hx.le]
  have hint : Integrable (fun x : ℝ => (x : ℂ) ^ s) ν := by
    change Integrable (fun x : ℝ => (x : ℂ) ^ s) (Measure.map (fun x : ℝ => c * x) μ)
    rw [integrable_map_measure (measurable_cpow_real s).aestronglyMeasurable hmap.aemeasurable]
    exact ((gammaKernel_integrable_cpow d hs).const_mul ((c : ℂ) ^ s)).congr heq.symm
  have hvalue : (∫ x, (x : ℂ) ^ s ∂ν) = (c : ℂ) ^ s * Complex.Gamma ((s + 1) / 2) ^ d := by
    change (∫ x, (x : ℂ) ^ s ∂Measure.map (fun x : ℝ => c * x) μ) = _
    rw [integral_map hmap.aemeasurable (measurable_cpow_real s).aestronglyMeasurable,
      integral_congr_ae heq, integral_const_mul, gammaKernel_cpow_integral d hs]
  rw [← hvalue]
  exact rnDeriv_hasMellin (scale_absContinuous (gammaKernel_absContinuous hd) hc.ne') hpos hint

end SawinMellinAux

#print axioms SawinMellinAux.gammaKernel_ae_pos
#print axioms SawinMellinAux.gammaKernel_moment
#print axioms SawinMellinAux.dirichletMajorant_moment
#print axioms SawinMellinAux.norm_tsum_weighted_le
#print axioms SawinMellinAux.gammaKernel_absContinuous
#print axioms SawinMellinAux.gammaDensity_moment
#print axioms SawinMellinAux.dirichletMajorant_eq_withDensity
#print axioms SawinMellinAux.dirichletMajorantDensity_ae_lt_top
#print axioms SawinMellinAux.ae_norm_tsum_scaledGammaDensity_le
#print axioms SawinMellinAux.gammaDensity_mellin

#print axioms SawinMellinAux.gammaKernel_cpow_integral
#print axioms SawinMellinAux.gammaDensity_hasMellin
#print axioms SawinMellinAux.scaledGammaDensity_hasMellin
