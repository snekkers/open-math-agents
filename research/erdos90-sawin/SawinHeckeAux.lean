import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two steps in the Hecke argument used by Louboutin, Theorem 2.
The Mellin integral splits under the reciprocal kernel identity, and
unit-bounded ideal coefficients admit Dedekind zeta as a Dirichlet majorant. -/

open Asymptotics Filter MeasureTheory NumberField Set
open scoped Asymptotics ENNReal Interval NumberField nonZeroDivisors Topology

namespace SawinHeckeAux

private theorem inv_image_Ioi_one : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : 0 < y := zero_lt_one.trans hy
    exact ⟨inv_pos.mpr hy0, (inv_lt_one₀ hy0).mpr hy⟩
  · intro hx
    exact ⟨x⁻¹, (one_lt_inv₀ hx.1).mpr hx.2, inv_inv x⟩

private theorem integral_Ioo_zero_one_eq_inv (f : ℝ → ℂ) :
    (∫ x in Ioo (0 : ℝ) 1, f x) = ∫ x in Ioi (1 : ℝ), ((x ^ 2)⁻¹ : ℝ) • f x⁻¹ := by
  have hderiv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x⁻¹) (Ioi 1) := fun _ _ _ _ h => inv_injective h
  rw [← inv_image_Ioi_one, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹)]

private theorem reciprocal_weight {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (((x ^ 2)⁻¹ : ℝ) : ℂ) * (x : ℂ) * ((x⁻¹ : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (-s) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hscale : (((x ^ 2)⁻¹ : ℝ) : ℂ) * (x : ℂ) = (x : ℂ) ^ (-1 : ℂ) := by
    rw [Complex.cpow_neg_one, Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp
  rw [hscale, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hx.le,
    ← Complex.cpow_neg, ← Complex.cpow_add _ _ hxC, show -(1 : ℂ) + -(s - 1) = -s by ring]

/-- The split Mellin formula at an arbitrary complex argument. This is the
change-of-variable step from the reciprocal kernel identity to equation (17). -/
theorem mellin_eq_split_of_reciprocal (S T : ℝ → ℂ) (W s : ℂ)
    (hS : MellinConvergent S s)
    (hrec : ∀ x > 1, S x⁻¹ = W * (x : ℂ) * T x) :
    mellin S s = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * S x) +
      W * (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) * T x) := by
  let f (x : ℝ) := (x : ℂ) ^ (s - 1) * S x
  change IntegrableOn f (Ioi 0) at hS
  change (∫ x in Ioi (0 : ℝ), f x) = _
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hS.mono_set Ioc_subset_Ioi_self) (hS.mono_set (Ioi_subset_Ioi (by norm_num))),
    integral_Ioc_eq_integral_Ioo, integral_Ioo_zero_one_eq_inv]
  have hsmall : (∫ x in Ioi (1 : ℝ), ((x ^ 2)⁻¹ : ℝ) • f x⁻¹) =
      W * (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) * T x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change ((x ^ 2)⁻¹ : ℝ) • (((x⁻¹ : ℝ) : ℂ) ^ (s - 1) * S x⁻¹) =
      W * ((x : ℂ) ^ (-s) * T x)
    rw [Complex.real_smul, hrec x hx, ← reciprocal_weight (zero_lt_one.trans hx) s]
    ring
  rw [hsmall, add_comm]

/-- At `s = 1` the split equation uses the weights `1` and `x⁻¹` of the
factor-two integral bound. -/
theorem mellin_one_eq_split_of_reciprocal (S T : ℝ → ℂ) (W : ℂ)
    (hS : MellinConvergent S 1)
    (hrec : ∀ x > 1, S x⁻¹ = W * (x : ℂ) * T x) :
    mellin S 1 = (∫ x in Ioi (1 : ℝ), S x) + W * (∫ x in Ioi (1 : ℝ), T x * ((x⁻¹ : ℝ) : ℂ)) := by
  simpa [Complex.cpow_neg_one, Complex.ofReal_inv, mul_comm] using
    mellin_eq_split_of_reciprocal S T W 1 hS hrec

/-- A functional equation reflects the inverse Mellin transform between
opposite lines. The line shift itself is a separate analytic condition. -/
theorem mellinInv_reflect_of_functional_eq (F G : ℂ → ℂ) (W : ℂ) (σ : ℝ)
    (hFE : ∀ z : ℂ, F (1 - z) = W * G z) {x : ℝ} (hx : 0 < x) :
    mellinInv (1 - σ) F x⁻¹ = W * (x : ℂ) * mellinInv σ G x := by
  let f (y : ℝ) := ((x⁻¹ : ℝ) : ℂ) ^ (-(((1 - σ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
    F (((1 - σ : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let g (y : ℝ) := (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * G ((σ : ℂ) + (y : ℂ) * Complex.I)
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpoint (y : ℝ) : f (-y) = (W * (x : ℂ)) * g y := by
    dsimp only [f, g]
    have hline : (((1 - σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
        1 - ((σ : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
    rw [hline, hFE, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hx.le,
      ← Complex.cpow_neg, neg_neg, sub_eq_add_neg, Complex.cpow_add _ _ hxC, Complex.cpow_one]
    ring
  have hIntegral : (∫ y, f y) = (W * (x : ℂ)) * ∫ y, g y := by
    calc
      _ = ∫ y : ℝ, f (-y) := (integral_neg_eq_self f volume).symm
      _ = _ := by rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall hpoint)
  unfold mellinInv
  change (1 / (2 * Real.pi) : ℝ) • (∫ y, f y) = (W * (x : ℂ)) * ((1 / (2 * Real.pi) : ℝ) • ∫ y, g y)
  rw [hIntegral]
  simp only [Complex.real_smul]
  ring

/-- Cauchy's rectangle argument for shifting lines in a Mellin inverse
transform, with the vanishing horizontal integrals stated explicitly. -/
theorem verticalIntegral_eq_of_horizontal_tendsto_zero (F : ℂ → ℂ) (a b : ℝ)
    (hF : Differentiable ℂ F)
    (ha : Integrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I)))
    (hb : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I)))
    (hTop : Tendsto (fun R : ℝ => ∫ t : ℝ in a..b, F ((t : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0))
    (hBottom : Tendsto (fun R : ℝ => ∫ t : ℝ in a..b, F ((t : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)) :
    (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I)) = ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I) := by
  let L := ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I)
  let R := ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I)
  let left (T : ℝ) := ∫ y : ℝ in -T..T, F ((a : ℂ) + (y : ℂ) * Complex.I)
  let right (T : ℝ) := ∫ y : ℝ in -T..T, F ((b : ℂ) + (y : ℂ) * Complex.I)
  have hl : Tendsto left atTop (𝓝 L) := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hr : Tendsto right atTop (𝓝 R) := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hzero (T : ℝ) :
      (∫ t : ℝ in a..b, F ((t : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ t : ℝ in a..b, F ((t : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * right T - Complex.I * left T = 0 := by
    simpa only [smul_eq_mul, right, left] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -T⟩ ⟨b, T⟩ hF.differentiableOn
  have hlim := ((hBottom.sub hTop).add (hr.const_mul Complex.I)).sub (hl.const_mul Complex.I)
  have hDiff : Complex.I * R - Complex.I * L = 0 := by
    have hlimZero := hlim.congr (fun T => hzero T)
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hlimZero tendsto_const_nhds
  exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp hDiff).symm

private theorem horizontal_tendsto_zero {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ → ℂ)
    {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc a b, ‖g R t‖ ≤ δ R) :
    Tendsto (fun R : ℝ => ∫ t in a..b, g R t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun R : ℝ => δ R * |b - a|)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [h] with R hR
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    apply hR t
    have ht' := uIoc_subset_uIcc ht
    rwa [uIcc_of_le hab] at ht'
  · have hc : Tendsto (fun _ : ℝ => |b - a|) atTop (𝓝 |b - a|) := tendsto_const_nhds
    simpa only [zero_mul] using hδ.mul hc

/-- Inverse Mellin transforms agree on two vertical lines when the weighted
integrand is entire, integrable on those lines, and decays uniformly along
both horizontal sides of the strip. -/
theorem mellinInv_eq_of_uniform_decay (F : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    {x : ℝ} (hx : 0 < x) (hF : Differentiable ℂ F) {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (ha : Integrable (fun y : ℝ => (x : ℂ) ^ (-((a : ℂ) + (y : ℂ) * Complex.I)) *
      F ((a : ℂ) + (y : ℂ) * Complex.I)))
    (hb : Integrable (fun y : ℝ => (x : ℂ) ^ (-((b : ℂ) + (y : ℂ) * Complex.I)) *
      F ((b : ℂ) + (y : ℂ) * Complex.I)))
    (hTop : ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc a b,
      ‖(x : ℂ) ^ (-((t : ℂ) + (R : ℂ) * Complex.I)) * F ((t : ℂ) + (R : ℂ) * Complex.I)‖ ≤ δ R)
    (hBottom : ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc a b,
      ‖(x : ℂ) ^ (-((t : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) *
        F ((t : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ ≤ δ R) :
    mellinInv a F x = mellinInv b F x := by
  let G (z : ℂ) := (x : ℂ) ^ (-z) * F z
  have hG : Differentiable ℂ G :=
    (differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul hF
  have heq := verticalIntegral_eq_of_horizontal_tendsto_zero G a b hG ha hb
    (horizontal_tendsto_zero hab _ hδ hTop) (horizontal_tendsto_zero hab _ hδ hBottom)
  exact congrArg ((1 / (2 * Real.pi) : ℝ) • ·) heq

section Coefficients

variable (K : Type*) [Field K] [NumberField K]

/-- The coefficient of the Dedekind zeta Dirichlet series at index `n`. -/
noncomputable def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

/-- Group any ideal weight by the integer norm of the ideal. A character
extended by zero at the conductor is one intended source of weights. -/
noncomputable def groupedCoefficient (χ : Ideal (𝓞 K) → ℂ) (n : ℕ) : ℂ := by
  let : Fintype {I : Ideal (𝓞 K) // I.absNorm = n} := (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact ∑ I : {I : Ideal (𝓞 K) // I.absNorm = n}, χ I.val

/-- Unit-bounded ideal weights give coefficients dominated by the Dedekind
zeta coefficients, including at ideals where the weight is zero. -/
theorem norm_groupedCoefficient_le (χ : Ideal (𝓞 K) → ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) (n : ℕ) : ‖groupedCoefficient K χ n‖ ≤ idealCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // I.absNorm = n} := (Ideal.finite_setOfPred_absNorm_eq n).fintype
  unfold groupedCoefficient
  calc
    _ ≤ ∑ I : {I : Ideal (𝓞 K) // I.absNorm = n}, ‖χ I.val‖ := norm_sum_le _ _
    _ ≤ ∑ _ : {I : Ideal (𝓞 K) // I.absNorm = n}, (1 : ℝ) :=
      Finset.sum_le_sum (fun I _ => hχ I.val)
    _ = _ := by simp [idealCount, Nat.card_eq_fintype_card]

private theorem idealCount_sum_div_tendsto :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, (idealCount K j : ℝ)) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  apply ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
  intro n
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, idealCount]
  congr 1
  norm_cast
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // I.absNorm = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun j _ => Ideal.finite_setOfPred_absNorm_eq j)]
  simp [Set.coe_eq_subtype]

/-- Absolute convergence of the Dedekind zeta Dirichlet series for `Re s > 1`. -/
theorem idealCount_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg _ (fun _ => Nat.cast_nonneg _) zero_le_one hs
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (r := (1 : ℝ)) (by
    simpa only [Real.rpow_one, RCLike.ofReal_real_eq_id, id_eq] using idealCount_sum_div_tendsto K)

/-- The grouped series with unit-bounded ideal weights is absolutely
convergent in the same half-plane as the Dedekind zeta series. -/
theorem groupedCoefficient_LSeriesSummable (χ : Ideal (𝓞 K) → ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (groupedCoefficient K χ) s := by
  refine (idealCount_LSeriesSummable K hs).norm.of_norm_bounded (fun n => ?_)
  apply LSeries.norm_term_le
  simpa using norm_groupedCoefficient_le K χ hχ n

/-- The real Mellin moment of the Dedekind coefficient majorant is finite
for `s > 1`, at any nonnegative scale. The indices here start at `n + 1`. -/
theorem idealCount_majorant_moment_ne_top {A s : ℝ} (hA : 0 ≤ A) (hs : 1 < s) :
    (∑' n : ℕ, ENNReal.ofReal (idealCount K (n + 1) : ℝ) *
      ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ s)) ≠ ∞ := by
  let g (n : ℕ) : ℂ := (idealCount K n : ℂ)
  have hSeries : LSeriesSummable g (s : ℂ) := idealCount_LSeriesSummable K (by simpa using hs)
  have hShift : Summable (fun n : ℕ => ‖LSeries.term g (s : ℂ) (n + 1)‖) :=
    (summable_nat_add_iff 1).2 hSeries.norm
  have hNorm (n : ℕ) : ‖LSeries.term g (s : ℂ) (n + 1)‖ =
      (idealCount K (n + 1) : ℝ) / ((n : ℝ) + 1) ^ s := by
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero n), Complex.ofReal_re]
    simp only [g, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]
  let f (n : ℕ) := (idealCount K (n + 1) : ℝ) * (A / ((n : ℝ) + 1)) ^ s
  have hf0 (n : ℕ) : 0 ≤ f n := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg hA (by positivity)) _)
  have hf : Summable f := by
    refine (hShift.mul_left (A ^ s)).congr fun n => ?_
    rw [hNorm]
    dsimp [f]
    rw [Real.div_rpow hA (by positivity)]
    ring
  change (∑' n : ℕ, ENNReal.ofReal (idealCount K (n + 1) : ℝ) *
      ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ s)) ≠ ∞
  simp_rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  change (∑' n, ENNReal.ofReal (f n)) ≠ ∞
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf]
  exact ENNReal.ofReal_ne_top

end Coefficients
end SawinHeckeAux

#print axioms SawinHeckeAux.mellin_eq_split_of_reciprocal
#print axioms SawinHeckeAux.mellin_one_eq_split_of_reciprocal
#print axioms SawinHeckeAux.norm_groupedCoefficient_le
#print axioms SawinHeckeAux.idealCount_LSeriesSummable
#print axioms SawinHeckeAux.groupedCoefficient_LSeriesSummable
#print axioms SawinHeckeAux.idealCount_majorant_moment_ne_top
#print axioms SawinHeckeAux.mellinInv_reflect_of_functional_eq
#print axioms SawinHeckeAux.verticalIntegral_eq_of_horizontal_tendsto_zero
#print axioms SawinHeckeAux.mellinInv_eq_of_uniform_decay
