import SawinIdealDirichletAux
import SawinQuadraticEulerAux

/-! Group the Dedekind Euler factors by restriction and apply the quadratic
local identity throughout the half-plane of absolute convergence. -/

open NumberField SawinIdealEulerAux SawinIdealDirichletAux
open scoped NumberField

namespace SawinQuadraticDirichletAux

private abbrev MaximalIdeal (K : Type*) [Field K] := {p : Ideal (𝓞 K) // p.IsMaximal}

private def maximalPrimeEquiv (K : Type*) [Field K] [NumberField K] :
    MaximalIdeal K ≃ PrimeIdeal K where
  toFun p := ⟨p.val, Ideal.prime_of_isPrime
    (Ring.ne_bot_of_isMaximal_of_not_isField p.prop (RingOfIntegers.not_isField K))
    p.prop.isPrime⟩
  invFun p := ⟨p.val, (Ideal.isPrime_of_prime p.prop).isMaximal p.prop.ne_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Quotient

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

private def idealUnder (P : MaximalIdeal K) : MaximalIdeal F :=
  let : P.val.IsMaximal := P.prop
  ⟨P.val.under (𝓞 F), inferInstance⟩

private def primesOverFiberEquiv (p : MaximalIdeal F) :
    p.val.primesOver (𝓞 K) ≃ {P : MaximalIdeal K // idealUnder F K P = p} where
  toFun P := ⟨⟨P.val, P.prop.1.isMaximal (Ideal.ne_bot_of_mem_primesOver
    (Ring.ne_bot_of_isMaximal_of_not_isField p.prop (RingOfIntegers.not_isField F)) P.prop)⟩,
    Subtype.ext P.prop.2.over.symm⟩
  invFun P := ⟨P.val.val, P.val.prop.isPrime, ⟨(congrArg Subtype.val P.prop).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Euler product of Dedekind zeta in the upper field, grouped by the
maximal ideal of the base field below each factor. -/
theorem hasProd_dedekindZeta_primesOver {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : MaximalIdeal F =>
      let : p.val.IsMaximal := p.prop
      SawinQuadraticEulerAux.extensionEulerFactor F K p.val s) (dedekindZeta K s) := by
  let v (p : MaximalIdeal F) := p.val.primesOver (𝓞 K)
  let u := idealUnder F K
  let e : (Σ p : MaximalIdeal F, v p) ≃ MaximalIdeal K :=
    (Equiv.sigmaCongrRight (primesOverFiberEquiv F K)).trans (Equiv.sigmaFiberEquiv u)
  let z (P : Ideal (𝓞 K)) : ℂ := (1 - (P.absNorm : ℂ) ^ (-s))⁻¹
  let b (P : MaximalIdeal K) := z P.val
  have hK : HasProd b (dedekindZeta K s) :=
    (maximalPrimeEquiv K).hasProd_iff.mpr (hasProd_dedekindZeta K hs)
  let f (P : Σ p : MaximalIdeal F, v p) := z P.2.val
  have hComposed : HasProd (b ∘ e) (dedekindZeta K s) := e.hasProd_iff.mpr hK
  have hval (P : Σ p : MaximalIdeal F, v p) : (e P).val = P.2.val := rfl
  have hSigma : HasProd f (dedekindZeta K s) :=
    hComposed.congr_fun (fun P => congrArg z (hval P).symm)
  let g (p : MaximalIdeal F) : ℂ :=
    let : p.val.IsMaximal := p.prop
    SawinQuadraticEulerAux.extensionEulerFactor F K p.val s
  have hLocal (p : MaximalIdeal F) : HasProd (fun P : v p => f ⟨p, P⟩) (g p) := by
    let : p.val.IsMaximal := p.prop
    let : Fintype (v p) := (IsDedekindDomain.primesOver_finite p.val (𝓞 K)).fintype
    exact hasProd_fintype (fun P : v p => f ⟨p, P⟩)
  exact HasProd.sigma (f := f) (g := g) hSigma hLocal

variable [Algebra.IsQuadraticExtension F K]

/-- The ideal Dirichlet series attached to quadratic splitting equals the
Dedekind zeta quotient throughout the half-plane of absolute convergence. -/
theorem quadraticIdeal_LSeries_eq_zetaQuotient {s : ℂ} (hs : 1 < s.re) :
    LSeries (SawinHeckeAux.groupedCoefficient F
      (SawinQuadraticEulerAux.quadraticIdealWeight F K)) s = dedekindZeta K s / dedekindZeta F s := by
  let χ := (SawinQuadraticEulerAux.quadraticIdealWeight F K).toMonoidHom
  have hχ : ∀ I, ‖χ I‖ ≤ 1 := SawinQuadraticEulerAux.norm_quadraticIdealWeight_le F K
  have hw := (maximalPrimeEquiv F).hasProd_iff.mpr (hasProd_weightedIdealLSeries F χ hχ hs)
  have hF : HasProd (fun p : MaximalIdeal F => (1 - (p.val.absNorm : ℂ) ^ (-s))⁻¹)
      (dedekindZeta F s) :=
    (maximalPrimeEquiv F).hasProd_iff.mpr (hasProd_dedekindZeta F hs)
  exact hw.unique (SawinQuadraticEulerAux.hasProd_quadratic_of_dedekindEulerProducts F K hs
    (dedekindZeta_ne_zero_of_one_lt_re F hs) hF (hasProd_dedekindZeta_primesOver F K hs))

end Quotient

end SawinQuadraticDirichletAux

#print axioms SawinQuadraticDirichletAux.hasProd_dedekindZeta_primesOver
#print axioms SawinQuadraticDirichletAux.quadraticIdeal_LSeries_eq_zetaQuotient
