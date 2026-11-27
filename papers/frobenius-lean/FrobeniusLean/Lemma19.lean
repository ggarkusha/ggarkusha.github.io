import Mathlib

/-!
# Lemma 1.9 and Proposition 1.7: the field theory

Formalisation of the field-theoretic steps in the proof of Theorem A of
G. Garkusha, *Frobenius and perfection in framed motives*.

In Lemma 1.9 (a universal homeomorphism `f : Y → X` induces an equivalence of small Nisnevich
sites), let `U → X` be étale, `u ∈ U` over `x ∈ X`, and `y ∈ Y` the point over `x`. Put
`F = κ(x)`, `L = κ(u)` (finite separable over `F`) and `E = κ(y)` (purely inseparable over `F`).
The points of `U ×_X Y` over `u` and `y` are the prime ideals of `E ⊗_F L`. The proof uses:

* `isField_tensorProduct`: `E ⊗_F L` is a field;
* `primeSpectrum_tensorProduct`: hence there is exactly one such point `u'`, and
  `κ(u') = E ⊗_F L`;
* `finrank_tensorProduct`: `[E ⊗_F L : E] = [L : F]`, i.e. `[κ(u') : κ(y)] = [κ(u) : κ(x)]`;
* `finrank_tensorProduct_eq_one_iff`: so `κ(x) → κ(u)` is an isomorphism if and only if
  `κ(y) → κ(u')` is, i.e. the Nisnevich lifting condition is preserved and reflected.

The same computation appears in Lemma 2.3(i). The proof of Proposition 1.7 (a descended
family is a Nisnevich cover) uses:

* `bijective_algebraMap_of_algHom`: a separable extension `L / F` that admits an `F`-embedding
  into a purely inseparable extension `E / F` is trivial.

The scheme-theoretic parts of these statements are not formalised.

Pinned to Mathlib `v4.36.0`.
-/

open scoped TensorProduct

namespace FrobeniusLean

variable {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]

/-- **Lemma 1.9 (residue fields).** If `E / F` is purely inseparable and `L / F` is separable,
then `E ⊗_F L` is a field. -/
theorem isField_tensorProduct [IsPurelyInseparable F E] [Algebra.IsSeparable F L] :
    IsField (E ⊗[F] L) := by
  -- embed `L` into an algebraic closure of `E`
  let φ : L →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  haveI : Algebra.IsSeparable F φ.fieldRange := AlgEquiv.Algebra.isSeparable φ.equivFieldRange
  -- the image of `L` is linearly disjoint from `E` over `F`
  have T := IntermediateField.linearDisjoint_of_isPurelyInseparable_of_isSeparable E φ.fieldRange
  rw [IntermediateField.linearDisjoint_iff] at T
  have H : (IsScalarTower.toAlgHom F E (AlgebraicClosure E)).fieldRange.LinearDisjoint
      φ.fieldRange := by
    rw [IntermediateField.linearDisjoint_iff']
    simp only [AlgHom.fieldRange_toSubalgebra] at T ⊢
    exact T.symm
  exact IntermediateField.LinearDisjoint.isField_of_isAlgebraic' H (Or.inr inferInstance)

/-- **Lemma 1.9 (degrees).** `[E ⊗_F L : E] = [L : F]`. -/
theorem finrank_tensorProduct : Module.finrank E (E ⊗[F] L) = Module.finrank F L := by
  rw [Module.finrank_baseChange]

/-- **Lemma 1.9 (Nisnevich condition).** `[κ(u') : κ(y)] = 1` if and only if
`[κ(u) : κ(x)] = 1`. -/
theorem finrank_tensorProduct_eq_one_iff :
    Module.finrank E (E ⊗[F] L) = 1 ↔ Module.finrank F L = 1 := by
  rw [finrank_tensorProduct]

/-- **Lemma 1.9 (points).** `Spec (E ⊗_F L)` has exactly one point. -/
theorem primeSpectrum_tensorProduct [IsPurelyInseparable F E] [Algebra.IsSeparable F L] :
    Nonempty (PrimeSpectrum (E ⊗[F] L)) ∧ Subsingleton (PrimeSpectrum (E ⊗[F] L)) := by
  have hF : IsField (E ⊗[F] L) := isField_tensorProduct
  have hnt : Nontrivial (E ⊗[F] L) := hF.nontrivial
  have hmax : (⊥ : Ideal (E ⊗[F] L)).IsMaximal := Ring.isField_iff_maximal_bot.mp hF
  refine ⟨PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt, ⟨fun P Q => ?_⟩⟩
  ext1
  rw [← hmax.eq_of_le P.isPrime.ne_top bot_le, ← hmax.eq_of_le Q.isPrime.ne_top bot_le]

/-- **Proposition 1.7 (Nisnevich covers).** A separable extension `L / F` that admits an
`F`-embedding into a purely inseparable extension `E / F` is trivial. -/
theorem bijective_algebraMap_of_algHom [Algebra.IsSeparable F L] [IsPurelyInseparable F E]
    (φ : L →ₐ[F] E) : Function.Bijective (algebraMap F L) := by
  refine ⟨(algebraMap F L).injective, fun x => ?_⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.mp (IsPurelyInseparable.inseparable F (φ x)
    ((Algebra.IsSeparable.isSeparable F x).map φ φ.injective))
  refine ⟨a, φ.injective ?_⟩
  rw [AlgHom.commutes]
  exact ha

end FrobeniusLean
