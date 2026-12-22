# Causal one-sided weights for stochastic convolutions and averages in Schatten classes

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/causal_onesided_stochastic_weights_and_schatten.pdf` by Dmitry Serikov.

## Results

A weight `w` on the line belongs to the one-sided class `A_r^-` if the average of `w` over `(c, c+l)` times the
`(r-1)`-st power of the average of `w^(-1/(r-1))` over `(c-l, c)` is bounded. Nonincreasing weights have constant at
most one; the two-sided constant of `e^(-αt)` on `(0, T)` tends to infinity with `T`.

| Theorem | Declaration |
|---|---|
| A bound for a causal operator with respect to `μ` holds with the same constant for `d μ`, `d` nonincreasing | `causal_transfer` |
| Two-weight testing theorem for averages over the past; the class is necessary and sufficient, with constants `1/2` and `2` | `pastAvg_bound`, `OneSided.pastAvg_bound`, `oneSided_of_pastAvg_bound` |
| The same for the kernels `2λ e^(-2λ(t-s))`, uniformly in `λ` | `OneSided.expMode_bound`, `oneSided_of_expMode_bound` |
| Separation from the two-sided class | `oneSided_expWeight`, `expTwoSided_eq`, `expTwoSided_tendsto` |
| Testing condition and Hölder bound for commutators in time | `commutator_bound`, `commutator_holder`, `oscillation_of_pastAvg_bound` |
| Known: averaging constant on the diagonal of the Schatten class of `N × N` matrices, that is `ℓ^q_N`, at least `2^(-1/2) N^(1/q-1/2)` for `p ≥ 2`, and at least `N^(1/q-1/2)` if `p = 2` | `averagingBound_growth`, `averagingBound_growth_two` |
| Known: randomised averaging constant on `ℓ^q_N` at `p = 2` at least `N^(1/2-1/q)` | `randomizedAveragingBound_growth` |
| Isometric identity in the Hilbert–Schmidt case | `hilbertSchmidt_isometry` |

The two bounds marked as known are finite-dimensional cases of results in the literature: van Neerven, Veraar and Weis,
Positivity 19 (2015), Proposition 5.1 (type 2), and Lorist, van Neerven, Veraar and Weis, arXiv:2608.20266,
Proposition 4.10 (cotype 2, with the same constant), see also Lorist and Roodenburg, arXiv:2612.29345, Proposition 3.2.
The formal proofs follow these sources; no novelty is claimed for them. For one weight, the characterisation of the
averages and of the exponential kernels follows from Sawyer's theorem on one-sided maximal functions; the two-weight
form with explicit constants is proved here directly.

No result from the literature is assumed as a hypothesis in the Lean development.

## Scope of the formalisation

The formal statements concern second moments: nonnegative functions `F = ‖g‖²` on the line and the exponent
`r = p/2`. Stochastic integrals, γ-radonifying operators, semigroups and the condition `(S_p)` itself are not
formalised; averages, exponential kernels and square functions on diagonal matrices take their place. The following
is proved in the paper only:

* the extension of weighted bounds for operator-valued stochastic kernels to the weights `v d`;
* stochastic maximal `L^p`-regularity, `p > 2`, of non-negative self-adjoint operators on Hilbert spaces for all
  weights in `A_(p/2)^-`, which uses the spectral theorem and Sawyer's maximal theorem;
* the commutator bound for exponential kernels with a Hölder function;
* the matching upper bounds for Schatten classes and the passage to Gaussian norms.

Not proved here: a `T(1)`-type theorem for general kernels and general weights in `A_(p/2)^-`, and a characterisation
of the commutator bounds by a one-sided Bloom space. That `S^q` satisfies `(S_p)` for `p > 2`, `2 ≤ q < ∞` is a theorem of
Lorist and Roodenburg (arXiv:2612.29345, Theorem 3.15), which is cited and not formalised.

## Modules

| Module | Content |
|---|---|
| `Averages` | averages over the past with a kernel, the testing theorem |
| `Weights` | the one-sided class, necessity, exponential weights |
| `Transfer` | causal operators and nonincreasing weights |
| `Modes` | exponential kernels as mixtures of averages |
| `Commutators` | oscillation kernels |
| `Schatten` | Schatten norms, lower bounds on the diagonal, the Hilbert–Schmidt identity |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py` compares the public
declarations in the compiled environment with `AxiomAudit.lean` and with the names annotated in the paper. The numerical
checks in `scripts/verify_causal_stochastic.py` need numpy; their output is `scripts/causal_stochastic_verification.json`.
They are floating-point checks and are not part of any proof.

## License

Apache-2.0.
