import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SawinCMNormalizationAux

/-! Glue a holomorphic quotient on a right half-plane to its reflection,
using the symmetry of the numerator and denominator completions. -/

open Complex Filter Set
open scoped Topology

namespace SawinRelativeReflectionAux

/-- The product identity on the right and the symmetry of the two entire
Dedekind factors give an entire symmetric extension of the relative factor.
The denominator needs to be nonzero at one point of the overlap. -/
theorem entire_relative_of_product {X Y R : ℂ → ℂ}
    (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y)
    (hXsym : ∀ z, X (1 - z) = X z) (hYsym : ∀ z, Y (1 - z) = Y z)
    (hR : DifferentiableOn ℂ R (Complex.re ⁻¹' Ioi (-1 : ℝ)))
    (hProd : ∀ z : ℂ, 1 < z.re → Y z = X z * R z)
    (hX0 : X ((3 : ℂ) / 2) ≠ 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H (1 - z) = H z) ∧
      EqOn H R (Complex.re ⁻¹' Ioi (-1 : ℝ)) := by
  let U := Complex.re ⁻¹' Ioi (-1 : ℝ)
  let V := Complex.re ⁻¹' Ioo (-1 : ℝ) 2
  let W := Complex.re ⁻¹' Iio (2 : ℝ)
  let z₀ : ℂ := 3 / 2
  let J (z : ℂ) := (1 : ℂ) - z
  have hJ : Differentiable ℂ J := by dsimp [J]; fun_prop
  have hU : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have hV : IsOpen V := isOpen_Ioo.preimage Complex.continuous_re
  have hW : IsOpen W := isOpen_Iio.preimage Complex.continuous_re
  have hUc : IsPreconnected U := ((convex_Ioi (-1 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hVc : IsPreconnected V := ((convex_Ioo (-1 : ℝ) 2).linear_preimage Complex.reLm).isPreconnected
  have hz₀U : z₀ ∈ U := by norm_num [z₀, U, Complex.div_ofNat_re]
  have hz₀V : z₀ ∈ V := by norm_num [z₀, V, Complex.div_ofNat_re]
  have hV₀ : V ⊆ U := fun _ hz => hz.1
  have hJW : MapsTo J W U := by
    intro z hz
    change z.re < 2 at hz
    change -1 < (1 - z).re
    simp only [sub_re, one_re]
    linarith
  have hV₁ : V ⊆ W := fun _ hz => hz.2
  have hIdentity : EqOn Y (fun z => X z * R z) U := by
    apply (hY.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      ((hX.differentiableOn.mul hR).analyticOnNhd hU) hUc hz₀U
    have hright : ∀ᶠ z in 𝓝 z₀, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [z₀, Complex.div_ofNat_re])
    exact hright.mono (fun z hz => hProd z hz)
  have hEqV : EqOn R (fun z => R (J z)) V := by
    have hRj : DifferentiableOn ℂ (R ∘ J) V :=
      hR.comp hJ.differentiableOn (hJW.mono hV₁ subset_rfl)
    apply ((hR.mono hV₀).analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq
      (hRj.analyticOnNhd hV) hVc hz₀V
    have hxAt : ContinuousAt X z₀ := hX.continuous.continuousAt
    have hnz : ∀ᶠ z in 𝓝 z₀, X z ≠ 0 := hxAt.eventually
      (isOpen_compl_singleton.mem_nhds (by simpa using hX0 : X z₀ ∈ ({0}ᶜ : Set ℂ)))
    filter_upwards [hV.mem_nhds hz₀V, hnz] with z hz he
    apply mul_left_cancel₀ he
    calc
      X z * R z = Y z := (hIdentity (hV₀ hz)).symm
      _ = Y (J z) := (hYsym z).symm
      _ = X (J z) * R (J z) := hIdentity (hJW (hV₁ hz))
      _ = X z * R (J z) := by rw [show X (J z) = X z from hXsym z]
  let H (z : ℂ) := if 0 < z.re then R z else R (J z)
  have hHU : EqOn H R U := by
    intro z hz
    change -1 < z.re at hz
    change (if 0 < z.re then R z else R (J z)) = R z
    split_ifs with hp
    · rfl
    · exact (hEqV ⟨hz, by linarith [le_of_not_gt hp]⟩).symm
  have hHW : EqOn H (fun z => R (J z)) W := by
    intro z hz
    change z.re < 2 at hz
    change (if 0 < z.re then R z else R (J z)) = R (J z)
    split_ifs with hp
    · exact hEqV ⟨by linarith, hz⟩
    · rfl
  refine ⟨H, ?_, ?_, hHU⟩
  · intro z
    by_cases hz : z ∈ U
    · have heU : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
      exact ((hR z hz).differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq
        (heU.mono (fun _ hw => hHU hw))
    · have hzW : z ∈ W := by
        change ¬-1 < z.re at hz
        change z.re < 2
        linarith [le_of_not_gt hz]
      have hRW : DifferentiableOn ℂ (R ∘ J) W := hR.comp hJ.differentiableOn hJW
      have heW : ∀ᶠ w in 𝓝 z, w ∈ W := hW.mem_nhds hzW
      exact ((hRW z hzW).differentiableAt (hW.mem_nhds hzW)).congr_of_eventuallyEq
        (heW.mono (fun _ hw => hHW hw))
  · intro z
    have hJJ : J (J z) = z := by dsimp [J]; ring
    by_cases hp : 0 < z.re
    · have hzU : z ∈ U := by change -1 < z.re; linarith
      have hzW : J z ∈ W := by change (1 - z).re < 2; simp only [sub_re, one_re]; linarith
      change H (J z) = H z
      rw [hHW hzW, hHU hzU]
      exact congrArg R hJJ
    · have hzW : z ∈ W := by change z.re < 2; linarith [le_of_not_gt hp]
      have hzU : J z ∈ U := hJW hzW
      change H (J z) = H z
      exact (hHU hzU).trans (hHW hzW).symm

section CM

open NumberField NumberField.InfinitePlace SawinCMNormalizationAux
open scoped NumberField

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]
  [IsTotallyReal F] [IsTotallyComplex K] [Algebra F K] [Algebra.IsQuadraticExtension F K]

private theorem real_dedekindPrefactor_ne_zero {s : ℂ} (hs : 0 < s.re) :
    dedekindPrefactor F s ≠ 0 := by
  have h0 : nrComplexPlaces F = 0 := IsTotallyReal.nrComplexPlaces_eq_zero F
  simp only [dedekindPrefactor, h0, pow_zero, mul_one]
  exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))

/-- Given the symmetric pole-cleared Dedekind completions and an entire
uncompleted quotient, the normalized CM completion extends to an entire
symmetric function with the prescribed residue value at one. -/
theorem cm_entire_completion_of_quotient
    (X Y g : ℂ → ℂ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y)
    (hXsym : ∀ z, X (1 - z) = X z) (hYsym : ∀ z, Y (1 - z) = Y z)
    (hXright : ∀ s : ℂ, 1 < s.re →
      X s = s * (s - 1) * (dedekindPrefactor F s * dedekindZeta F s))
    (hYright : ∀ s : ℂ, 1 < s.re →
      Y s = s * (s - 1) * (dedekindPrefactor K s * dedekindZeta K s))
    (hg : Differentiable ℂ g)
    (hq : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H (1 - z) = H z) ∧
      (∀ z : ℂ, 1 < z.re → H z = relativeCompletedSeries F K z) ∧
      H 1 = (relativeScale F K : ℂ) *
        ((dedekindZeta_residue K : ℂ) / (dedekindZeta_residue F : ℂ)) := by
  let C : ℂ := (relativeConstant F : ℂ)
  let R (s : ℂ) := (relativeScale F K : ℂ) ^ s *
    Complex.Gamma ((s + 1) / 2) ^ Module.finrank ℚ F * g s
  have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < relativeConstant F from Real.exp_pos _).ne'
  have hA : (relativeScale F K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (relativeScale_pos F K).ne'
  have hR : DifferentiableOn ℂ R (Complex.re ⁻¹' Ioi (-1 : ℝ)) := by
    intro s hs
    have hpos : 0 < ((s + 1) / 2).re := by
      change -1 < s.re at hs
      rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
      linarith
    have hΓ : DifferentiableAt ℂ Complex.Gamma ((s + 1) / 2) :=
      Complex.differentiableAt_Gamma _ (fun n hn => by
        have h := congrArg Complex.re hn
        simp only [neg_re, natCast_re] at h
        linarith [Nat.cast_nonneg (α := ℝ) n])
    have hg' : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((s + 1) / 2)) s :=
      hΓ.comp s (by fun_prop)
    exact (((differentiableAt_id.const_cpow (Or.inl hA)).mul (hg'.pow _)).mul
      (hg s)).differentiableWithinAt
  have hRright (s : ℂ) (hs : 1 < s.re) : R s = relativeCompletedSeries F K s := by
    rw [relativeCompletedSeries_eq_zetaQuotient F K hs, hq s hs,
      mul_div_cancel_right₀ _ (SawinIdealDirichletAux.dedekindZeta_ne_zero_of_one_lt_re F hs)]
  have hProd (s : ℂ) (hs : 1 < s.re) : Y s = (C * X s) * R s := by
    have hD : dedekindPrefactor F s * dedekindZeta F s ≠ 0 :=
      mul_ne_zero (real_dedekindPrefactor_ne_zero F (zero_lt_one.trans hs))
        (SawinIdealDirichletAux.dedekindZeta_ne_zero_of_one_lt_re F hs)
    have he := (div_eq_iff hD).mp (cm_completedDedekind_ratio F K hs)
    rw [hYright s hs, hXright s hs, hRright s hs, he]
    change _ = ((relativeConstant F : ℂ) * _) * _
    ring
  have h₀ : (3 : ℂ) / 2 ≠ 0 := by norm_num
  have h₁ : (3 : ℂ) / 2 - 1 ≠ 0 := by norm_num
  have hre : 1 < ((3 : ℂ) / 2).re := by norm_num [Complex.div_ofNat_re]
  have hX0 : C * X ((3 : ℂ) / 2) ≠ 0 := by
    rw [hXright _ hre]
    exact mul_ne_zero hC (mul_ne_zero (mul_ne_zero h₀ h₁)
      (mul_ne_zero (real_dedekindPrefactor_ne_zero F (zero_lt_one.trans hre))
        (SawinIdealDirichletAux.dedekindZeta_ne_zero_of_one_lt_re F hre)))
  obtain ⟨H, hH, hsym, hEq⟩ := entire_relative_of_product
    (hX.const_mul C) hY (fun s => by simp [hXsym s]) hYsym hR hProd hX0
  have hRight (s : ℂ) (hs : 1 < s.re) : H s = relativeCompletedSeries F K s :=
    (hEq (show -1 < s.re by linarith)).trans (hRright s hs)
  refine ⟨H, hH, hsym, hRight, ?_⟩
  have hCt : ContinuousAt (fun s : ℝ => H (s : ℂ)) 1 :=
    hH.continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hLimit : Tendsto (fun s : ℝ => H (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((relativeScale F K : ℂ) *
        ((dedekindZeta_residue K : ℂ) / (dedekindZeta_residue F : ℂ)))) := by
    refine (tendsto_relativeCompletedSeries_one F K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hRight (s : ℂ) (by simpa using (Set.mem_Ioi.mp hs : 1 < s))).symm
  simpa only [Complex.ofReal_one] using tendsto_nhds_unique
    (hCt.tendsto.mono_left nhdsWithin_le_nhds) hLimit

end CM

end SawinRelativeReflectionAux

#print axioms SawinRelativeReflectionAux.entire_relative_of_product
#print axioms SawinRelativeReflectionAux.cm_entire_completion_of_quotient
