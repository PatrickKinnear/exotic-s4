module

public import ExoticS4.Paper.Characters.MixedDerivationOrder
public import ExoticS4.Paper.Characters.MatchingSpreading
public import TauCeti.RingTheory.Valuation.ToAdditive

/-!
# Mixed derivatives at the finite places of the parameter line

The parameter derivative and the coefficient derivative preserve every finite
valuation ring of the rational function field. This realizes the mixed
derivative estimate for the actual determinant used in the ruled-surface
pole test of X 1253–1265.
-/

public section

open Polynomial TauCeti

namespace ExoticS4.Characters

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {q : L[X]} (hq : Irreducible q)

private theorem addVal_eq_place_ord (P : Place L (RatFunc L)) {f : RatFunc L} (hf : f ≠ 0) :
    P.valuation.addVal f = (P.ord f : WithTop ℤ) :=
  Valuation.addVal_eq_coe.mpr (P.valuation_eq_exp_neg_ord hf)

private theorem polynomial_integral_adic (p : L[X]) :
    0 ≤ (Place.adicOfIrreducible hq).valuation.addVal (algebraMap L[X] (RatFunc L) p) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [addVal_eq_place_ord _ (RatFunc.algebraMap_ne_zero hp),
    Place.ord_adicOfIrreducible_algebraMap hq]
  exact_mod_cast (Int.natCast_nonneg (multiplicity q p))

/-- Integrality of the derivatives of the constants and parameter implies that the derivation
preserves the finite valuation ring. -/
theorem derivation_integral_adic_of_C_X (D : Derivation k (RatFunc L) (RatFunc L))
    (hC : ∀ a : L, 0 ≤ (Place.adicOfIrreducible hq).valuation.addVal (D (RatFunc.C a)))
    (hX : 0 ≤ (Place.adicOfIrreducible hq).valuation.addVal (D RatFunc.X)) (f : RatFunc L)
    (hf : 0 ≤ (Place.adicOfIrreducible hq).valuation.addVal f) :
    0 ≤ (Place.adicOfIrreducible hq).valuation.addVal (D f) := by
  let v := (Place.adicOfIrreducible hq).valuation.addVal
  let ι := algebraMap L[X] (RatFunc L)
  have hpoly (p : L[X]) : 0 ≤ v (D (ι p)) := by
    induction p using Polynomial.induction_on with
    | C a => exact (RatFunc.algebraMap_C a) ▸ hC a
    | add a b ha hb =>
      rw [map_add, map_add]
      exact v.map_le_add ha hb
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
      apply v.map_le_add <;> rw [v.map_mul]
      · exact add_nonneg (polynomial_integral_adic hq _)
          (by simpa only [ι, RatFunc.algebraMap_X] using hX)
      · exact add_nonneg (polynomial_integral_adic hq _) ih
  by_cases hf0 : f = 0
  · simp [hf0]
  have hreg : ¬q ∣ f.denom := by
    rw [← Place.ord_adicOfIrreducible_neg_iff hq, not_lt]
    rw [addVal_eq_place_ord _ hf0] at hf
    exact_mod_cast hf
  have hden : v (ι f.denom) = 0 := by
    rw [addVal_eq_place_ord _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)),
      Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd hq hreg, WithTop.coe_zero]
  have hmul : ι f.denom * f = ι f.num := by
    rw [mul_comm]
    exact (eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))).mp
      (RatFunc.num_div_denom f).symm
  have hDmul : ι f.denom * D f = D (ι f.num) - f * D (ι f.denom) := by
    have H := congrArg D hmul
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at H
    exact eq_sub_of_add_eq H
  change 0 ≤ v (D f)
  rw [← zero_add (v (D f)), ← hden, ← v.map_mul, hDmul, hden]
  apply v.map_le_sub (hpoly _)
  rw [v.map_mul]
  exact add_nonneg hf (hpoly _)

/-- The parameter derivative is normalized by its value on the affine parameter. -/
@[simp] theorem parameterDerivation_X : parameterDerivation L RatFunc.X = 1 := by
  change ((kaehlerBasisRatFunc L).coord ()) (KaehlerDifferential.D L _ RatFunc.X) = 1
  rw [← kaehlerBasisRatFunc_apply L ()]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Parameter differentiation preserves the valuation ring at every finite parameter place. -/
theorem parameterDerivation_integral_adic (f : RatFunc L)
    (hf : 0 ≤ (Place.adicOfIrreducible hq).valuation.addVal f) :
    0 ≤ (Place.adicOfIrreducible hq).valuation.addVal (parameterDerivation L f) := by
  apply derivation_integral_adic_of_C_X hq _ _ _ f hf
  · intro a
    rw [← RatFunc.algebraMap_eq_C, Derivation.map_algebraMap]
    simp
  · simp

/-- A coefficient derivation preserves the valuation ring at every finite parameter place,
including places where it differentiates the defining irreducible polynomial nontrivially. -/
theorem coefficientDerivation_integral_adic (δ : Derivation k L L) (f : RatFunc L)
    (hf : 0 ≤ (Place.adicOfIrreducible hq).valuation.addVal f) :
    0 ≤ (Place.adicOfIrreducible hq).valuation.addVal (coefficientDerivation δ f) := by
  apply derivation_integral_adic_of_C_X hq _ _ _ f hf
  · intro a
    rw [coefficientDerivation_C, ← RatFunc.algebraMap_C]
    exact polynomial_integral_adic hq _
  · simp

/-- The determinant used in the matching-family pole test gains at least
`e - 1` orders at the finite parameter place where the base coordinate has
contact order `e` with a ground-field scalar. The estimate holds for every rational function. -/
theorem finite_mixedDerivation_order (δ : Derivation k L L) {t : RatFunc L} {c : k} {e : ℤ}
    (ht : (Place.adicOfIrreducible hq).valuation.addVal (t - algebraMap k (RatFunc L) c) =
      (e : WithTop ℤ)) (f : RatFunc L) :
    (Place.adicOfIrreducible hq).valuation.addVal f + ((e - 1 : ℤ) : WithTop ℤ) ≤
      (Place.adicOfIrreducible hq).valuation.addVal
        (parameterDerivation L t * coefficientDerivation δ f -
         parameterDerivation L f * coefficientDerivation δ t) := by
  let π := algebraMap L[X] (RatFunc L) q
  have hπ : (Place.adicOfIrreducible hq).valuation.addVal π = 1 := by
    rw [addVal_eq_place_ord _ (RatFunc.algebraMap_ne_zero hq.ne_zero),
      Place.ord_adicOfIrreducible_algebraMap_irreducible hq hq]
    simp
  have H := mixedDerivation_order _ ((parameterDerivation L).restrictScalars k)
    (coefficientDerivation δ) (parameterDerivation_integral_adic hq)
    (coefficientDerivation_integral_adic hq δ) hπ ht f
  rw [mixedDerivation_sub_algebraMap, mixedDerivation_apply] at H
  simpa only [Derivation.restrictScalars_apply, mul_comm (coefficientDerivation δ t)] using H

end ExoticS4.Characters
