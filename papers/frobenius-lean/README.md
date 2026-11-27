# FrobeniusLean

A Lean 4 / Mathlib formalisation of two parts of G. Garkusha,
*Frobenius and perfection in framed motives*.

| File | Content | Inputs |
|---|---|---|
| `FrobeniusLean/Lemma12.lean` | The commutative-algebra steps in the proof of Lemma 1.2 (and the case `a = b = -1` of Lemma 1.1) | Mathlib only |
| `FrobeniusLean/Theorem16.lean` | The logical part of Lemma 1.2 (second assertion), Proposition 1.4 and Theorem 1.6 (local step) | Geometric identities taken as hypotheses |
| `FrobeniusLean/Lemma19.lean` | The field theory in Lemma 1.9 (and Lemma 2.3(i)) and in the Nisnevich-cover step of Proposition 1.7 | Mathlib only |
| `FrobeniusLean/TheoremA.lean` | The final deduction of Theorem A, in Mathlib's sheaf cohomology | Proposition 1.7, Lemmas 1.8–1.9 and [GP, Theorem 1.1] taken as hypotheses |

## Status

**Not yet compiled.** The code was written without access to a Lean toolchain. Every Mathlib
declaration it uses was checked against the source of Mathlib `v4.36.0`
(commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), to which the project is pinned. Mathlib is
built with the Lean module system, so the proofs avoid unfolding Mathlib definitions and use
named lemmas instead. A few small repairs may still be needed on the first build.

## Building

With [elan](https://github.com/leanprover/elan) installed, run in this directory:

```
lake exe cache get
lake build
```

To confirm that no `sorry` or extra axiom is used, compile a scratch file containing

```lean
import FrobeniusLean
#print axioms FrobeniusLean.X_pow_sub_X_eq_prod
#print axioms FrobeniusLean.AdditivePresheaf.bijective_frobenius_local
#print axioms FrobeniusLean.isField_tensorProduct
#print axioms FrobeniusLean.strictlyA1Invariant_of_perfection
```

The expected output lists only `propext`, `Classical.choice` and `Quot.sound`.

## Correspondence with the paper

Equation numbers refer to the compiled paper: (1.1) is `eq:units`, (1.2) `eq:thetap`,
(1.5) `eq:framepower`, (1.6) `eq:ambientpower`, (1.7) `eq:exact`, (1.9) `eq:composites`,
(1.11) `eq:sections`, (1.12) `eq:big-small-comparison`, (1.13) `eq:strictK`.

### `Lemma12.lean` (fully formal)

`p` is prime and `A` is a commutative ring of characteristic `p` (think `A = 𝒪(X)` or `𝒪(X)[λ]`).

| Step of the proof of Lemma 1.2 | Lean |
|---|---|
| Step 1: `t^p - t = ∏_{c ∈ 𝔽_p} (t - c)` | `X_pow_sub_X_eq_prod` (over `𝔽_p`: `X_pow_sub_X_eq_prod_zmod`) |
| Step 1: the zeros of `t^p - t` at points are exactly `𝔽_p` | `pow_eq_self_iff` |
| Step 1: `R[t]/(t^p - λt)` is finite free of rank `p` over `R = 𝒪(X)[λ]` | `monic_X_pow_sub_C_mul_X`, `free_zeroScheme`, `finite_zeroScheme`, `finrank_zeroScheme` |
| Steps 2–3: the sections `t = c`, resp. `t = λc + a`, are pairwise disjoint | `isCoprime_sections` |
| Step 3: `f_{c,λ} = ∏_{a ∈ 𝔽_p} (t - λc - a)` | `pow_sub_self_eq_prod` |
| Step 3: `f_{c,1} = t^p - t` | `sub_pow_sub_sub_eq` |
| Step 4: `w = 1 - u^{p-1}` vanishes exactly on `𝔽_p^×` | `pow_pred_eq_one_iff` |
| Step 4: `u^p - u = (-u)(1 - u^{p-1})` and the endpoints of `H` | `neg_mul_one_sub_pow_pred`, `homotopy_endpoints` |
| Step 4: `(w_μ · (-u)) = (u)` on `W` | `span_unit_mul_neg` |
| Lemma 1.1, `a = b = -1`: `diag(-1,-1)` is a product of elementary matrices | `elementary_cube_sq` |

The scheme-theoretic statements (supports, étale neighbourhoods, framed homotopies) are not
formalised; each lemma is the algebraic fact used at that step.

### `Theorem16.lean` (conditional)

| Paper | Lean |
|---|---|
| `ℤF_*(k)` | a preadditive category `C` |
| `f ≃ g` (modulo additive `𝔸¹`-homotopies) | `Homotopic N f g`, i.e. `f - g ∈ N X Y` |
| additive framed presheaf `𝓜`, `c ↦ c^*` | `AdditivePresheaf R M`, `𝓜.act X Y c` |
| `𝔸¹`-invariance | `𝓜.KillsHomotopies N` |
| `Θ_{p,n,X} = θ_{p,X}^{∘n}` | `compPow (θ X) n` |
| Lemma 1.2, second assertion | `isUnit_act_theta`, `isUnit_act_compPow` |
| Proposition 1.4 | `frobenius_natural` (cancellation step: `act_eq_of_homotopic_comp`) |
| Theorem 1.6 for `U` with étale coordinates | `bijective_frobenius_local` (abstract form: `bijective_act_of_transfer`) |

Hypotheses: (1.1) with `a = b = -1`, (1.2), (1.5)–(1.7) and (1.9), stated as `Homotopic`
relations; `KillsHomotopies`; quasi-stability; `p` invertible in `R`.

Not formalised: framed correspondences and their composition; the homotopies of
Lemmas 1.1, 1.3 and 1.5 and the proof of (1.9); the construction of `tr_U`; the reduction in
Theorem 1.6 to a Zariski basis.

Mathlib composes diagrammatically: `f ≫ g` is `g ∘ f`. For example `F_U ∘ tr_U` is `tr ≫ F`.

### `Lemma19.lean` (fully formal)

`F = κ(x)`, `L = κ(u)` separable over `F`, `E = κ(y)` purely inseparable over `F`.

| Step | Lean |
|---|---|
| Lemma 1.9: `κ(u) ⊗_{κ(x)} κ(y)` is a field | `isField_tensorProduct` |
| Lemma 1.9: exactly one point `u'` above `u` and `y` | `primeSpectrum_tensorProduct` |
| Lemma 1.9: `[κ(u') : κ(y)] = [κ(u) : κ(x)]` | `finrank_tensorProduct` |
| Lemma 1.9: the Nisnevich condition is preserved and reflected | `finrank_tensorProduct_eq_one_iff` |
| Proposition 1.7: a separable subextension of a purely inseparable extension is trivial | `bijective_algebraMap_of_algHom` |

### `TheoremA.lean` (conditional)

`strictlyA1Invariant_of_perfection` proves, for arbitrary sites, that strict `𝔸¹`-invariance
of `𝒜_K` (as `Sheaf.cohomologyPresheaf`) transfers to `𝒜`, given base change `B`, the
compatibility `(X × 𝔸¹)_K ≅ X_K × 𝔸¹_K`, and isomorphisms `Hⁿ(X, 𝒜) ≅ Hⁿ(X_K, 𝒜_K)` natural
in `X`. These hypotheses are the outputs of Proposition 1.7, Lemmas 1.8–1.9 and [GP, Theorem 1.1].

Not formalised for Theorem A: the Nisnevich topology on `Sm/k`, framed correspondences,
Proposition 1.7, Lemma 1.8, the scheme-level part of Lemma 1.9, and [GP, Theorem 1.1].
