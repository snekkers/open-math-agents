import Mathlib.Analysis.SpecialFunctions.Log.Summable
import SawinDedekindAux
import SawinHeckeAux
import SawinIdealEulerAux

/-! The Euler products for Dedekind zeta and the quadratic ideal series
in the half-plane of absolute convergence. -/

open NumberField SawinIdealEulerAux
open scoped ENNReal NumberField

namespace SawinIdealDirichletAux

section Dirichlet

variable (K : Type*) [Field K] [NumberField K]

private noncomputable def idealTerm (χ : Ideal (𝓞 K) →* ℂ) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := χ I * (I.absNorm : ℂ) ^ (-s)
  map_one' := by simp only [map_one, Nat.cast_one, Complex.one_cpow, mul_one]
  map_mul' I J := by
    simp only [map_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_mul]
    ac_rfl

private theorem idealTerm_norm_summable (χ : Ideal (𝓞 K) →* ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : NonzeroIdeal K => ‖idealTerm K χ s I.val‖ := by
  have hb : Summable fun n : ℕ => (n : ℝ) ^ (-s.re) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hBound := SawinDedekindAux.tsum_idealNorm_rpow_le K s.re
  have hRight : (∑' n : ℕ, ENNReal.ofReal ((n : ℝ) ^ (-s.re))) ^ Module.finrank ℚ K ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hb]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hNorm (I : NonzeroIdeal K) : ‖idealTerm K χ s I.val‖ ≤ (I.val.absNorm : ℝ) ^ (-s.re) := by
    have hI : 0 < I.val.absNorm :=
      Nat.pos_of_ne_zero (fun hi => I.prop (Ideal.absNorm_eq_zero_iff.mp hi))
    change ‖χ I.val * (I.val.absNorm : ℂ) ^ (-s)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hI, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hχ I.val)
  have hLeft : (∑' I : NonzeroIdeal K, ENNReal.ofReal ‖idealTerm K χ s I.val‖) ≠ ∞ :=
    ne_top_of_le_ne_top hRight ((ENNReal.tsum_le_tsum
      (fun I => ENNReal.ofReal_le_ofReal (hNorm I))).trans hBound)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hLeft

private theorem prime_norm_gt_one (p : PrimeIdeal K) : 1 < p.val.absNorm := by
  have hn0 : p.val.absNorm ≠ 0 := fun h => p.prop.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have hn1 : p.val.absNorm ≠ 1 := fun h =>
    (Ideal.isPrime_of_prime p.prop).ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private theorem prime_parameter_norm_lt_one (p : PrimeIdeal K) {s : ℂ} (hs : 0 < s.re) :
    ‖(p.val.absNorm : ℂ) ^ (-s)‖ < 1 := by
  have hn := prime_norm_gt_one K p
  rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hn), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (neg_lt_zero.mpr hs)

private def idealNormFiberEquiv (n : ℕ) (hn : n ≠ 0) :
    {I : Ideal (𝓞 K) // I.absNorm = n} ≃
      {I : NonzeroIdeal K // I.val.absNorm = n} where
  toFun I := ⟨⟨I.val, fun h => hn (I.prop.symm.trans (h ▸ Ideal.absNorm_bot))⟩, I.prop⟩
  invFun I := ⟨I.val.val, I.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the absolutely convergent ideal sum by integer norm to obtain the
ordinary Dirichlet series used for the analytic estimates. -/
theorem idealSum_eq_LSeries (χ : Ideal (𝓞 K) →* ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    (∑' I : NonzeroIdeal K, idealTerm K χ s I.val) =
      LSeries (SawinHeckeAux.groupedCoefficient K χ) s := by
  have hsum := (idealTerm_norm_summable K χ hχ hs).of_norm.hasSum
  refine (hsum.tsum_fiberwise (fun I : NonzeroIdeal K => I.val.absNorm)).tsum_eq.symm.trans ?_
  change (∑' n, ∑' I : {I : NonzeroIdeal K // I.val.absNorm = n},
    idealTerm K χ s I.val.val) = _
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    have : IsEmpty {I : NonzeroIdeal K // I.val.absNorm = 0} :=
      ⟨fun I => I.val.prop (Ideal.absNorm_eq_zero_iff.mp I.prop)⟩
    simp
  rw [← (idealNormFiberEquiv K n hn).tsum_eq, LSeries.term_of_ne_zero hn]
  let : Fintype {I : Ideal (𝓞 K) // I.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  rw [tsum_fintype]
  change (∑ I : {I : Ideal (𝓞 K) // I.absNorm = n},
    χ I.val * (I.val.absNorm : ℂ) ^ (-s)) = _
  simp only [fun I : {I : Ideal (𝓞 K) // I.absNorm = n} => I.prop]
  rw [← Finset.sum_mul, Complex.cpow_neg, ← div_eq_mul_inv]
  rfl

/-- Euler product for the Dirichlet series of any multiplicative ideal
weight bounded in norm by one. -/
theorem hasProd_weightedIdealLSeries (χ : Ideal (𝓞 K) →* ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : PrimeIdeal K => (1 - χ p.val * (p.val.absNorm : ℂ) ^ (-s))⁻¹)
      (LSeries (SawinHeckeAux.groupedCoefficient K χ) s) := by
  have hp (p : PrimeIdeal K) : ‖idealTerm K χ s p.val‖ < 1 := by
    change ‖χ p.val * (p.val.absNorm : ℂ) ^ (-s)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ p.val)).trans_lt
      (prime_parameter_norm_lt_one K p (zero_lt_one.trans hs))
  exact (idealSum_eq_LSeries K χ hχ hs) ▸
    hasProd_idealSum K (idealTerm K χ s) hp (idealTerm_norm_summable K χ hχ hs)

private theorem groupedCoefficient_one (n : ℕ) :
    SawinHeckeAux.groupedCoefficient K (1 : Ideal (𝓞 K) →* ℂ) n =
      (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ) := by
  let : Fintype {I : Ideal (𝓞 K) // I.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  simp [SawinHeckeAux.groupedCoefficient, Nat.card_eq_fintype_card]

/-- Dedekind zeta has the Euler product over nonzero prime ideals. -/
theorem hasProd_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : PrimeIdeal K => (1 - (p.val.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  have hcoeff : SawinHeckeAux.groupedCoefficient K (1 : Ideal (𝓞 K) →* ℂ) =
      (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ)) :=
    funext (groupedCoefficient_one K)
  have h := hasProd_weightedIdealLSeries K (1 : Ideal (𝓞 K) →* ℂ)
    (fun _ => by simp) hs
  rw [hcoeff] at h
  simpa only [MonoidHom.one_apply, one_mul, dedekindZeta] using h

/-- The absolutely convergent Dedekind zeta factorization is nonzero. -/
theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  let x (p : PrimeIdeal K) := (p.val.absNorm : ℂ) ^ (-s)
  let e (p : PrimeIdeal K) : NonzeroIdeal K := ⟨p.val, p.prop.ne_zero⟩
  have hinj : Function.Injective e := by
    intro p q h
    exact Subtype.ext (congrArg (fun I : NonzeroIdeal K => I.val) h)
  have habs : Summable (fun p => ‖x p‖) := by
    have h := idealTerm_norm_summable K (1 : Ideal (𝓞 K) →* ℂ) (fun _ => by simp) hs
    refine (h.comp_injective hinj).congr (fun p => ?_)
    change ‖idealTerm K (1 : Ideal (𝓞 K) →* ℂ) s p.val‖ = ‖x p‖
    simp [x, idealTerm]
  have hprod := ((Complex.multipliable_one_add_of_summable habs.of_norm.neg).hasProd)
  have hInv := (hasProd_dedekindZeta K hs).mul hprod
  have hOne (p : PrimeIdeal K) : (1 - x p)⁻¹ * (1 + -x p) = 1 := by
    rw [← sub_eq_add_neg]
    apply inv_mul_cancel₀
    intro hp
    have hn := prime_parameter_norm_lt_one K p (zero_lt_one.trans hs)
    change ‖x p‖ < 1 at hn
    rw [(sub_eq_zero.mp hp).symm] at hn
    simp at hn
  have heq := (hInv.congr_fun (fun p => (hOne p).symm)).unique hasProd_one
  intro hz
  simp [hz] at heq

end Dirichlet

end SawinIdealDirichletAux

#print axioms SawinIdealDirichletAux.idealSum_eq_LSeries
#print axioms SawinIdealDirichletAux.hasProd_weightedIdealLSeries
#print axioms SawinIdealDirichletAux.hasProd_dedekindZeta
#print axioms SawinIdealDirichletAux.dedekindZeta_ne_zero_of_one_lt_re
