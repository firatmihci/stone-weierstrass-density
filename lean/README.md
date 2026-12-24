# Nuclear case below a covering number: Lean 4 formalization

Lean 4 proof of Theorem A of the paper *The noncommutative Stone-Weierstrass question and the density of the subalgebra* (`../Mihci-Stone-Weierstrass-Density.pdf`, Sections 2 and 13). Lean 4.37.0; Mathlib is pinned in `lakefile.toml`.

To check it: `lake exe cache get` (downloads the compiled Mathlib), then `lake build`. The file `NuclearCase/Axioms.lean` prints the axioms used by every main theorem.

## Final theorem

`main_theorem` in `NuclearCase/Wep.lean`:

> Let `A` be a unital C*-algebra, `κ` an infinite cardinal with (MC_κ), and `B` a norm-closed unital *-subalgebra of `A` with a dense subset of size at most `κ`. Suppose any two pure states of `A` that agree on `B` are equal. If `B` is nuclear or has the weak expectation property, then `B = A`.

```lean
theorem main_theorem {A : Type u} [CStarAlgebra A] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hMC : MC κ) (B : StarSubalgebra ℂ A) [IsClosed (B : Set A)] (hB : DensityLE B κ)
    (hsep : ∀ f ∈ pureStates A, ∀ g ∈ pureStates A, (∀ b ∈ B, f b = g b) → f = g)
    (h : IsNuclear B ∨ HasWEP B) : B = ⊤
```

Every hypothesis here is a hypothesis of the informal theorem. No step of the proof is assumed. (MC_κ) is a set-theoretic hypothesis in both versions; it is not proved, except for `κ = ℵ₀`. The definitions chosen for "nuclear" and "WEP" matter: see Differences.

All main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit`, new `axiom` or `native_decide`. Toolchain program `leanchecker`, which replays compiled proofs in the kernel, accepts each of the 13 proof modules when run one at a time.

## Definitions

| Lean | Meaning |
|---|---|
| `IsPos f` | `f : A → ℂ` is linear and `f(a*a) ≥ 0` for all `a` |
| `states A`, `pureStates A` | positive `f` with `f(1) = 1`, topology of pointwise convergence; extreme points of that set |
| `MC κ` | for every compact Hausdorff `X` with a topological basis of size at most `κ` and every regular Borel probability measure on it, no family of at most `κ` closed null sets covers `X` |
| `DensityLE X κ` | `X` has a dense subset of size at most `κ` |
| `FiniteReturn j α` | the finite return property at the state `α` (step 4 of the text) |
| `HasAdditiveExtension j` | there is an additive map `E` from positive functionals on `B` to positive functionals on `A` with `E(g)` restricting to `g` |
| `HasBidualMap j` | there is a positive linear `F : A → B**` that is the canonical inclusion on `B` |
| `IsNuclear B` | completely positive approximation property: the identity of `B` is a point-norm limit of completely positive contractive maps `B → M_n → B` (Mathlib's completely positive maps) |
| `HasWEP B` | for some representation `π : B → B(H)` there is a positive linear `Φ : B(H) → B**` with `Φ ∘ π` the canonical inclusion |

`j : B → A` is an injective unital *-homomorphism; the final theorems use the inclusion of a subalgebra.

## Theorems, stage by stage

All of these are **proved**. The "uses" column lists what each statement takes as a hypothesis.

| Stage | Theorem (file) | Statement in words | Uses |
|---|---|---|---|
| 1 | `surjective_of_determined` (Final) | if states of `A` are determined by their restriction to `B`, then `B = A` | nothing else |
| 2 | `surjective_of_finiteReturn` (Return) | an additive positive extension operator and finite return at every state give `B = A` | `HasAdditiveExtension`, `FiniteReturn` |
| 2 | `HasBidualMap.hasAdditiveExtension` (Return) | composing with `F : A → B**` is such an operator | `HasBidualMap` |
| 3 | `restrict_pure` (Purity) | a pure state of `A` restricts to a pure state of `B` | separation |
| 3 | `unique_extension`, `existsUnique_extension` (Purity) | a pure state of `B` has exactly one state extension to `A`, and it is pure | separation |
| 4 | `finiteReturn_of_measure` (Partition) | if `α` has a representing regular probability measure for which every compact set of positive measure contains a pure state, then finite return holds at `α` | separation, that measure |
| 5 | `exists_maximal_representing` (Maximal) | every state has a maximal regular representing probability measure (Choquet, Bishop-de Leeuw) | nothing else |
| 5 | `midSet_null` (Maximal) | `N(a, ε)` is null for a maximal measure | maximality |
| 5 | `MC_aleph0` (Covering) | (MC_ℵ₀) holds | nothing else |
| 5 | `exists_pure_mem` (Covering) | under (MC_κ), if at most `κ` elements distinguish the states, every compact set of positive measure for a maximal measure contains a pure state | `MC κ` |
| 6 | `surjective_of_MC`, `eq_top_of_MC` (Main) | the theorem, given `HasAdditiveExtension` or `F : A → B**`; includes the reduction to `C*(B, a)` | `MC κ`, separation, that map |
| 6 | `IsNuclear.hasAdditiveExtension`, `eq_top_of_nuclear` (Nuclear) | the extension operator exists for nuclear `B`; nuclear case | `MC κ`, separation |
| 6 | `eq_top_of_nuclear_separable` (Nuclear) | separable nuclear case, with no covering hypothesis | separation |
| 6 | `exists_positive_extension` (Wep) | a representation `B → B(H)` extends to a positive map `A → B(H)` (the part of Arveson's theorem that is needed) | nothing else |
| 6 | `HasWEP.hasBidualMap`, `eq_top_of_WEP`, `main_theorem` (Wep) | step 5 of the text, WEP case, combined theorem | `MC κ`, separation |

## Sanity checks (`Sanity.lean`, all proved)

- `hypotheses_satisfiable`: for every separable `A`, with `B = A` and `κ = ℵ₀`, all hypotheses of `eq_top_of_MC` hold together. Since the conclusion is `B = A`, there can be no example with `B ≠ A`.
- `separation_needed`: the statement of `eq_top_of_MC` without separation is **false** (a proved negation, not a failed attempt). The example is the diagonal matrices in `M₂(ℂ)`, with `F` the diagonal expectation.
- `diag2_not_separating`: hence the diagonal does not separate the pure states of `M₂(ℂ)`, so the separation hypothesis has content.
- `not_MC_continuum`: (MC_𝔠) is false, since points cover `[0,1]`. So `MC` is a real restriction.
- `isNuclear_matrix`, `hasWEP_BH`: `M_n` satisfies `IsNuclear` and `B(H)` satisfies `HasWEP`.

## Differences from the informal text

1. **Nuclear** means the completely positive approximation property. Its equivalence with the tensor product definition (Choi-Effros, Kirchberg) is not formalized. The text goes from nuclear to WEP without saying so; the Lean proof does not use that implication, it builds `E` directly from the approximating maps.
2. **WEP.** Lance's definition asks for a unital completely positive map for the universal representation. `HasWEP` asks only for some representation and a positive map. It is formally weaker, so the theorem covers Lance's definition, but the one-line implication itself is not formalized.
3. **Bidual.** `B**` is the Banach space bidual; an element is positive if it is nonnegative on positive functionals. No von Neumann algebra structure is used.
4. **Stage 1** uses one Hahn-Banach separation in `A_sa × A_sa` instead of the Jordan decomposition.
5. **Stage 3** uses the GNS representation, a Radon-Nikodym lemma and Schur's lemma, all proved here. Instead of reducing subspaces it compares the vectors `ξ ± iTξ` for a selfadjoint `T` commuting with `B`.
6. **Stage 5.** `N(a, ε)` is defined for all `a`, not only selfadjoint ones, with the convex function `|w(a)|²`. The measure is split with the M. Riesz extension theorem. Maximality is tested against all Borel probability measures and all continuous convex functions.
7. **Neighbourhoods** in stage 4 are explicit closed polydiscs, so convexity is a norm estimate.
8. **Universes.** `A` lives in `Type u`, `κ` in `Cardinal.{u}`, and (MC_κ) speaks about spaces in `Type u`.

## Not formalized

Theorems B and C of the paper; that MA_κ implies (MC_κ), the equivalence with `κ < cov(N_κ)`, the values in particular models, and everything about Kennedy's example.
