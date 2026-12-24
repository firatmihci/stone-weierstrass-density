# The noncommutative Stone-Weierstrass question and the density of the subalgebra

**Fırat Mıhcı** · Mihci AI Studios LLC
**AI contributions** · OpenAI GPT-6.3 Astra (development of the proofs) · Anthropic Claude (audits, parts of the proofs, Lean formalization, manuscripts)

[Paper (PDF)](Mihci-Stone-Weierstrass-Density.pdf) · [LaTeX source](main.tex) · [Guide for a referee](reader-guide.md) · [Lean 4 proof of Theorem A](lean/) · [Companion paper on the separable case (PDF)](separable/Mihci-Stone-Weierstrass-Separable.pdf)

Kaplansky asked in 1951 whether a C\*-subalgebra B of a C\*-algebra A that separates the pure states of A must be all of A. M. Kennedy's preprint [hexagon:2612.06411](https://hexagonmath.org/abs/2612.06411) (23 December 2026, unrefereed) answers the general question in the negative, with an example of density continuum. T. Zhang's preprint [hexagon:2611.01252](https://hexagonmath.org/abs/2611.01252) (unrefereed) gives a positive answer when B or A/B is separable. This paper studies what happens in between. It does not claim to answer the general question.

## Results

| Theorem | Statement (1 in B, B separates the pure states of A) | Rests on |
|---|---|---|
| **A** | If B is nuclear or has the weak expectation property, and its density is below a certain covering number m_Rad, then B = A. | textbook results; **proved in Lean 4** in [lean/](lean/) |
| **B** | Under Martin's axiom, B = A for every B of density below the continuum. | an **unrefereed** theorem of A. Marrakchi ([arXiv:2606.23636](https://arxiv.org/abs/2606.23636)) and refereed results |
| **C** | If [0,1] can be partitioned into λ closed Lebesgue-null sets, there is a nuclear counterexample of density λ. The construction is a modification of Kennedy's. | textbook results; the proof is written out in full |

Consequence: the least density of a nuclear counterexample lies between two cardinal characteristics of the continuum. It equals the continuum under Martin's axiom, and it is consistently smaller than the continuum. If ZFC is consistent, the positive statement for nuclear B of density at most ℵ1 can be neither proved nor refuted in ZFC.

The companion paper in [separable/](separable/) gives another route to the case of separable B. Zhang's preprint claims a more general theorem and was posted earlier.

## Status

These are preprints for review. They have not been refereed and **no human expert has checked them**. Several AI audits found no fatal error; they do not replace a check by a human expert. Only Theorem A has a formal proof. No claim of priority is made: the literature search was limited (MathSciNet, zbMATH and Google Scholar were not searched). Corrections are very welcome; please open an issue.

## Checking the Lean proof

```sh
cd lean
lake exe cache get
lake build
```

The build prints the axioms used by each main theorem (only `propext`, `Classical.choice`, `Quot.sound`). [lean/README.md](lean/README.md) lists the definitions, the exact statement and what is not formalized.

## Contributions

Fırat Mıhcı selected the problem, set the direction of the work and its mathematical architecture, and directed the verification, which was carried out by AI audits and, for Theorem A, by a formal proof in Lean 4. The author takes responsibility for the text. The mathematical arguments were developed by OpenAI's GPT-6.3 Astra; Anthropic's Claude audited them, contributed parts of Sections 2, 11 and 12, and wrote the Lean proof and the manuscripts.

Text and PDF: CC BY 4.0.
