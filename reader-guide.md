# Reader guide for the expert

**File:** `Mihci-Stone-Weierstrass-Density.pdf` (51 pages). **Status:** preprint, not refereed. Fırat Mıhcı selected the problem, set the direction of the work and its mathematical architecture, and directed the verification. The arguments were developed by GPT-6.3 Astra and audited by Claude, which also contributed parts of Sections 2, 11 and 12 and wrote the Lean proof and the manuscript. No human expert has checked it. Theorem A is also proved formally in Lean 4 (Section 13); Theorems B and C are not. No claim of priority.

**Claim.** 1\_A ∈ B ⊆ A are C\*-algebras and B separates P(A). A has any density.

| Theorem | Statement | Rests on |
|---|---|---|
| **A** | dens B < 𝔪\_Rad and B nuclear (or WEP) ⇒ B = A. 𝔪\_Rad is the least κ such that some compact space of weight ≤ κ with a Radon probability is covered by κ closed null sets | textbook results only; formal proof in Lean 4 |
| **B** | MA\_κ and dens B ≤ κ ⇒ B = A (dens B < min(𝔭, 𝔪\_Rad) suffices) | **unrefereed:** Marrakchi, arXiv:2606.23636v2, Theorem A. Also refereed theorems of Popa, Connes, Connes–Størmer, Haagerup, Takesaki |
| **C** | A partition of ℤ₃ into λ nonempty compact Haar-null sets gives a proper separating inclusion of nuclear algebras of density λ | textbook results only. The construction is a modification of M. Kennedy's (hexagon:2612.06411v1); all steps are proved |

**Consequence.** 𝔪\_Rad ≤ (least density of a nuclear counterexample) ≤ ḿ ≤ 𝔠, where ḿ is the least size of a partition of [0,1] into closed Lebesgue-null sets, a known cardinal. The middle number is 𝔠 under Martin's axiom, and ℵ₁ < 𝔠 is consistent by a theorem of Baumgartner and Miller (proof included, Prop. 12.6). The two bounds differ in the Cohen model. If ZFC is consistent, the positive statement for nuclear B with dens B ≤ ℵ₁ is independent of ZFC. For arbitrary B this needs Theorem B.

**The proofs in ten lines**

1. Under (MC\_κ) a maximal representing measure on S(A) sees pure states in every compact set of positive measure (Lemma 2.4).
2. Finite return: a state is approximated by sums of *arbitrary* extensions of the pieces of its restriction (Lemma 2.5). So a UCP map A → B\*\* fixing B forces B = A. This is Theorem A.
3. B: it suffices to treat factor summands of B\*\* whose commutant R (in standard form, after cutting down) contains an irreducible separable-predual subfactor Q with expectation (Lemma 4.3, Prop. 4.9).
4. B: partitions in Q pinch normal functionals on all of R (Prop. 5.3). A minimal compact set 𝒦 of UCP maps, stable under Q-columns, is separable (Lemma 6.2).
5. B: a zero minimal vector gives, by a filter on open sets of 𝒦, a state whose minorants all restrict to multiples of a nonpure state. This contradicts separation (Theorem 7.1).
6. B: nonzero minimal vectors give retractions in all types (Theorem 8.3, Appendix A). Glue (Section 9).
7. C: a separable pair C ⊆ D = C\*(C,p) = C\*(C,q), two representations agreeing on C, ‖q − θ(q)‖ = √3/2 (Lemma 11.2).
8. C: each null set F carries one family of irreducibles of D. Its distinguished vectors are found in any representation (Lemmas 11.5, 11.6, Prop. 11.7).
9. C: a tree with one branch per family gives B ⊊ A (Prop. 11.8, 11.10). Residual parameter operators are kept in the commutants (Lemmas 11.12, 11.13).
10. C: if ρ(A)′ is finite-dimensional, a contraction gives ρ(B)′ = ρ(A)′ (Prop. 11.16). Apply this to irreducibles and to sums of two.

**Where to attack first**

1. Theorem C: Lemma 11.6(b), Prop. 11.8 (compatibility), Lemma 11.13, Step 1 of Prop. 11.16 (here the sets F must cover ℤ₃).
2. Theorem B: Input 5.1, Prop. 7.8 with Lemmas 7.5 and 7.6, Prop. 4.9, property (E4) in Prop. 8.2, Appendix A.4 and A.5 (type III₁).
3. Theorem A: Lemma 2.4 in the nonmetrizable case.
4. Set theory: Prop. 12.3 (ℤ₃ and [0,1] give the same cardinal), Prop. 12.4 (𝔡 ≤ ḿ), Prop. 12.6.

**Other external inputs, all refereed or textbook (proofs not checked):** Popa, CMP 384 (2021), Lemma 5.4 and Theorem 5.5(1°), whose type III₀ step is partly an exercise there; nuclear ⇔ injective bidual; Brian, J. Symb. Log. 89 (2024), Theorem 2.4 (only for Prop. 12.3); Miller 1980, Theorem 6 (one remark); values in the Cohen model; Solovay–Tennenbaum. Section 14 says which statements were read.

**Search limits:** MathSciNet, zbMATH and Google Scholar were not searched. A limited web, arXiv and Hexagon search, repeated for Theorem C, found no earlier statement of the three theorems.

**Not claimed:** the exact value of the least density in ZFC, any result on the bicentralizer problem, simplicity of the algebras in Theorem C.
