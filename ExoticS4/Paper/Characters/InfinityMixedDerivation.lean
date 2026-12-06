module

public import ExoticS4.Paper.Characters.FiniteMixedDerivation
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.RingTheory.Derivation.Basic

/-!
# Mixed derivatives in the inverse parameter coordinate

In the chart with parameter `X⁻¹`, the parameter derivative is `-X² ∂/∂X`.
Inversion identifies its valuation ring with the local ring at the finite
place `X = 0`. The resulting mixed determinant is exactly the coefficient on
the inverse chart in the ruled-surface pole test of X 1253–1265.
-/

public section

open Polynomial TauCeti

namespace ExoticS4.Characters

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Integrality at infinity of the derivatives of constants and of the inverse
parameter suffices for preservation of the valuation ring there. -/
theorem derivation_integral_infty_of_C_inv_X (D : Derivation k (RatFunc L) (RatFunc L))
    (hC : ∀ a : L, 0 ≤ (Place.infty L).valuation.addVal (D (RatFunc.C a)))
    (hX : 0 ≤ (Place.infty L).valuation.addVal (D RatFunc.X⁻¹)) (f : RatFunc L)
    (hf : 0 ≤ (Place.infty L).valuation.addVal f) :
    0 ≤ (Place.infty L).valuation.addVal (D f) := by
  let e := TauCeti.RatFunc.branchPointAut L (Equiv.swap 0 2)
  let P := Place.adicOfIrreducible (irreducible_X (R := L))
  have heX : e RatFunc.X = RatFunc.X⁻¹ := TauCeti.RatFunc.branchPointAut_swap_zero_two_X
  have heX' : e.symm RatFunc.X = RatFunc.X⁻¹ := by
    apply e.injective
    simp [heX]
  have hP : P.map e = Place.infty L := by
    apply Place.X_notMem_integers_iff_eq_infty.mp
    rw [Place.mem_integers_iff_ord_nonneg, not_le, Place.ord_map, heX', Place.ord_inv]
    simp [P]
  have hv (g : RatFunc L) :
      P.valuation.addVal (e.symm g) = (Place.infty L).valuation.addVal g := by
    rw [← hP, Valuation.addVal_apply, Valuation.addVal_apply, Place.valuation_map]
  let D' := D.conjAlgEquiv (e.restrictScalars k).symm
  have hconj (g : RatFunc L) : D' g = e.symm (D (e g)) := by
    exact Derivation.conjAlgEquiv_apply D (e.restrictScalars k).symm g
  have hC' (a : L) : 0 ≤ P.valuation.addVal (D' (RatFunc.C a)) := by
    rw [hconj, hv, ← RatFunc.algebraMap_eq_C, e.commutes]
    exact hC a
  have hX' : 0 ≤ P.valuation.addVal (D' RatFunc.X) := by
    rw [hconj, hv, heX]
    exact hX
  have H := derivation_integral_adic_of_C_X (irreducible_X (R := L)) D' hC' hX'
    (e.symm f) (by rwa [← hv] at hf)
  change 0 ≤ P.valuation.addVal (D' (e.symm f)) at H
  rwa [hconj, e.apply_symm_apply, hv] at H

/-- Differentiation in the inverse coordinate preserves the valuation ring at infinity. -/
theorem inverseParameterDerivation_integral_infty (f : RatFunc L)
    (hf : 0 ≤ (Place.infty L).valuation.addVal f) :
    0 ≤ (Place.infty L).valuation.addVal (-(RatFunc.X ^ 2) * parameterDerivation L f) := by
  let d := -((RatFunc.X : RatFunc L) ^ 2) • parameterDerivation L
  change 0 ≤ (Place.infty L).valuation.addVal (d f)
  apply derivation_integral_infty_of_C_inv_X d _ _ f hf
  · intro a
    rw [← RatFunc.algebraMap_eq_C, Derivation.map_algebraMap]
    simp
  · change 0 ≤ (Place.infty L).valuation.addVal
      (-(RatFunc.X ^ 2) * parameterDerivation L RatFunc.X⁻¹)
    rw [Derivation.leibniz_inv, parameterDerivation_X, smul_eq_mul, mul_one]
    have h : -(RatFunc.X ^ 2 : RatFunc L) * -((RatFunc.X : RatFunc L)⁻¹ ^ 2) = 1 := by
      rw [neg_mul_neg, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    rw [h]
    simp

/-- Differentiating coefficients fixes the inverse parameter and preserves the valuation ring
at infinity. -/
theorem coefficientDerivation_integral_infty (δ : Derivation k L L) (f : RatFunc L)
    (hf : 0 ≤ (Place.infty L).valuation.addVal f) :
    0 ≤ (Place.infty L).valuation.addVal (coefficientDerivation δ f) := by
  apply derivation_integral_infty_of_C_inv_X _ _ _ f hf
  · intro a
    rw [coefficientDerivation_C]
    by_cases h : δ a = 0
    · simp [h]
    · have hC : RatFunc.C (δ a) ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr h
      rw [Valuation.addVal_eq_coe.mpr ((Place.infty L).valuation_eq_exp_neg_ord hC),
        ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap]
      simp
  · simp [Derivation.leibniz_inv]

/-- The order bound at the infinite parameter place, including the `-X²` factor
from changing parameter in the mixed differential. -/
theorem infty_mixedDerivation_order (δ : Derivation k L L) {t : RatFunc L} {c : k} {e : ℤ}
    (ht : (Place.infty L).valuation.addVal (t - algebraMap k (RatFunc L) c) = (e : WithTop ℤ))
    (f : RatFunc L) :
    (Place.infty L).valuation.addVal f + ((e - 1 : ℤ) : WithTop ℤ) ≤
      (Place.infty L).valuation.addVal (-(RatFunc.X ^ 2) *
        (parameterDerivation L t * coefficientDerivation δ f -
         parameterDerivation L f * coefficientDerivation δ t)) := by
  let d := (-((RatFunc.X : RatFunc L) ^ 2) • parameterDerivation L).restrictScalars k
  have hd (g : RatFunc L) : d g = -(RatFunc.X ^ 2) * parameterDerivation L g := rfl
  have hπ : (Place.infty L).valuation.addVal (RatFunc.X : RatFunc L)⁻¹ = 1 := by
    rw [Valuation.addVal_eq_coe.mpr ((Place.infty L).valuation_eq_exp_neg_ord
      (inv_ne_zero RatFunc.X_ne_zero)), Place.ord_infty_inv_X]
    rfl
  have H := mixedDerivation_order _ d (coefficientDerivation δ)
    (inverseParameterDerivation_integral_infty) (coefficientDerivation_integral_infty δ) hπ ht f
  rw [mixedDerivation_sub_algebraMap, mixedDerivation_apply, hd, hd] at H
  convert H using 2
  ring

end ExoticS4.Characters
