import NuclearCase.Return

/-!
# Extending matrix coefficients (the finite dimensional Arveson theorem)

A completely positive map `B → M_n` corresponds to a positive functional on
`M_n(B)`; extend that functional to `M_n(A)` and read off coefficients.
Only positivity (not complete positivity) of the extension is recorded.
-/

set_option linter.style.haveILetI false

open scoped ComplexOrder CStarAlgebra
open Set Filter Topology

namespace NuclearCase

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Positive functionals extend along injective unital *-homomorphisms. -/
theorem exists_isPos_extension (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) {g : B → ℂ}
    (hg : IsPos g) : ∃ f : A → ℂ, IsPos f ∧ f ∘ j = g := by
  by_cases h0 : g 1 = 0
  · exact ⟨0, IsPos.zero, by rw [hg.eq_zero h0]; rfl⟩
  obtain ⟨f, hf, he⟩ := exists_state_extension j hj (hg.normalize h0)
  have h1 := Complex.nonneg_iff.mp hg.one_nonneg
  have hr : (g 1).re ≠ 0 := fun hz => h0 (Complex.ext hz (by simp [← h1.2]))
  refine ⟨(g 1).re • f, hf.1.smul h1.1, ?_⟩
  change (g 1).re • (f ∘ j) = g
  rw [he, smul_inv_smul₀ hr]

/-- The unital *-homomorphism `M_n(B) → M_n(A)`. -/
noncomputable def matrixHom [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
    [StarOrderedRing B] (j : B →⋆ₐ[ℂ] A) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun M := M.map j
  map_one' := by
    ext p q
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  map_mul' M N := by ext p q; simp [CStarMatrix.mul_apply]
  map_zero' := by ext p q; simp
  map_add' M N := by ext p q; simp
  commutes' z := by
    ext p q
    by_cases h : p = q
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h]
  map_star' M := by
    ext p q
    exact map_star j (M q p)

theorem exists_coeff_extension (j : B →⋆ₐ[ℂ] A) (hj : Function.Injective j) {n : ℕ}
    (φ : Fin n → Fin n → B →ₗ[ℂ] ℂ)
    (hpos : ∀ Y : Fin n → Fin n → B, 0 ≤ ∑ p, ∑ q, φ p q (∑ k, star (Y k p) * Y k q)) :
    ∃ φ' : Fin n → Fin n → A →ₗ[ℂ] ℂ, (∀ p q b, φ' p q (j b) = φ p q b) ∧
      ∀ (l : Fin n → ℂ) (a : A), 0 ≤ ∑ p, ∑ q, star (l p) * l q * φ' p q (star a * a) := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  let s : CStarMatrix (Fin n) (Fin n) B → ℂ := fun X => ∑ p, ∑ q, φ p q (X p q)
  have hs : IsPos s := by
    refine ⟨⟨fun X Y => ?_, fun z X => ?_⟩, fun Y => ?_⟩
    · simp [s, Finset.sum_add_distrib]
    · simp [s, Finset.mul_sum]
    · have := hpos fun k p => Y k p
      simpa [s, CStarMatrix.mul_apply, CStarMatrix.star_apply] using this
  have hinj : Function.Injective (matrixHom j n) := CStarMatrix.map_injective hj
  obtain ⟨S, hS, hSs⟩ := exists_isPos_extension (matrixHom j n) hinj hs
  let e (p q : Fin n) (a : A) : CStarMatrix (Fin n) (Fin n) A :=
    CStarMatrix.ofMatrix (Matrix.single p q a)
  let φ' (p q : Fin n) : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => S (e p q a)
      map_add' := fun a b => by
        rw [← hS.lin.map_add]
        congr 1
        simp [e, Matrix.single_add]
      map_smul' := fun z a => by
        rw [RingHom.id_apply, ← hS.lin.map_smul]
        congr 1
        simp [e, Matrix.smul_single] }
  refine ⟨φ', fun p q b => ?_, fun l a => ?_⟩
  · have h1 : e p q (j b) = matrixHom j n (CStarMatrix.ofMatrix (Matrix.single p q b)) := by
      ext p' q'
      change Matrix.single p q (j b) p' q' = j (Matrix.single p q b p' q')
      by_cases h : p = p' ∧ q = q'
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, Matrix.single_apply_of_ne _ _ _ _ _ h, map_zero]
    change S (e p q (j b)) = _
    rw [h1]
    refine (congrFun hSs _).trans ?_
    change ∑ p', ∑ q', φ p' q' (Matrix.single p q b p' q') = _
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · simp
    · intro q' _ hq
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hq h.2.symm), map_zero]
    · simp
    · intro p' _ hp
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hp h.1.symm), map_zero]
    · simp
  · rcases n with _ | n
    · simp
    let T : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) A := fun k q => if k = 0 then l q • a else 0
    have hTa (k q) : T k q = if k = 0 then l q • a else 0 := rfl
    have hTs (p k) : star T p k = if k = 0 then star (l p • a) else 0 := by
      change star (T k p) = _
      rw [hTa]
      split_ifs <;> simp
    have hT : star T * T = ∑ p, ∑ q, (star (l p) * l q) • e p q (star a * a) := by
      ext p q
      have h2 : (∑ p', ∑ q', (star (l p') * l q') • e p' q' (star a * a)) p q =
          ∑ p', ∑ q', (star (l p') * l q') • Matrix.single p' q' (star a * a) p q := by
        change (∑ p', ∑ q', (star (l p') * l q') • (Matrix.single p' q' (star a * a) :
          Matrix (Fin (n+1)) (Fin (n+1)) A)) p q = _
        simp only [Matrix.sum_apply, Matrix.smul_apply]
      rw [h2, CStarMatrix.mul_apply, Finset.sum_eq_single 0, Finset.sum_eq_single p,
        Finset.sum_eq_single q]
      · rw [hTs, hTa, ite_eq_left rfl, ite_eq_left rfl, Matrix.single_apply_same, star_smul,
          smul_mul_smul_comm]
      · intro q' _ hq
        rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hq h.2), smul_zero]
      · simp
      · intro p' _ hp
        refine Finset.sum_eq_zero fun q' _ => ?_
        rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hp h.1), smul_zero]
      · simp
      · intro k _ hk
        rw [hTa, ite_eq_right hk, mul_zero]
      · simp
    have h3 := hS.nonneg T
    have hlin := (IsLinearMap.mk' S hS.lin)
    have h4 : S (star T * T) = ∑ p, ∑ q, (star (l p) * l q) * S (e p q (star a * a)) := by
      rw [hT]
      change IsLinearMap.mk' S hS.lin _ = _
      simp only [map_sum, map_smul, IsLinearMap.mk'_apply, smul_eq_mul]
    rw [h4] at h3
    exact h3

/-- Pointwise limits along an ultrafilter: positive maps `T i : A → B` which
converge to the identity on `B` give an additive positive extension. -/
theorem hasAdditiveExtension_of_limit {ι : Type*} (U : Ultrafilter ι) (j : B →⋆ₐ[ℂ] A)
    (T : ι → A →ₗ[ℂ] B) (hpos : ∀ i a, ∃ c, T i (star a * a) = star c * c)
    (hlim : ∀ b, Tendsto (fun i => T i (j b)) U (𝓝 b)) : HasAdditiveExtension j := by
  classical
  have hP {g : B → ℂ} (hg : IsPos g) (i : ι) : IsPos (g ∘ T i) := by
    refine ⟨((IsLinearMap.mk' g hg.lin) ∘ₗ T i).isLinear, fun a => ?_⟩
    obtain ⟨c, hc⟩ := hpos i a
    rw [Function.comp_apply, hc]
    exact hg.nonneg c
  have hgl {g : B → ℂ} (hg : IsPos g) (b : B) :
      Tendsto (fun i => g (T i (j b))) U (𝓝 (g b)) :=
    (hg.continuous.tendsto b).comp (hlim b)
  have hex (g : B → ℂ) (a : A) : ∃ z, IsPos g → Tendsto (fun i => g (T i a)) U (𝓝 z) := by
    by_cases hg : IsPos g
    swap
    · exact ⟨0, fun h => absurd h hg⟩
    have h1 : Tendsto (fun i => (g (T i 1)).re) U (𝓝 (g 1).re) := by
      have := hgl hg 1
      rw [map_one] at this
      exact (Complex.continuous_re.tendsto _).comp this
    have h2 : ∀ᶠ i in (U : Filter ι), g (T i a) ∈ Metric.closedBall (0 : ℂ)
        (((g 1).re + 1) * ‖a‖) := by
      filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one _))] with i hi
      rw [mem_closedBall_zero_iff]
      refine ((hP hg i).norm_le a).trans ?_
      gcongr
      exact hi.le
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (((g 1).re + 1) * ‖a‖)).ultrafilter_le_nhds'
      (U.map fun i => g (T i a)) h2
    exact ⟨z, fun _ => hz⟩
  choose E hE using hex
  refine ⟨E, fun g hg => ⟨⟨fun a b => ?_, fun z a => ?_⟩, fun a => ?_⟩, fun g h hg hh => ?_,
    fun g hg => ?_⟩
  · refine tendsto_nhds_unique (hE g _ hg) (((hE g a hg).add (hE g b hg)).congr fun i => ?_)
    rw [map_add, hg.lin.map_add]
  · refine tendsto_nhds_unique (hE g _ hg) (((hE g a hg).const_smul z).congr fun i => ?_)
    rw [map_smul, hg.lin.map_smul]
  · exact isClosed_Ici.mem_of_tendsto (hE g _ hg) (Eventually.of_forall fun i => (hP hg i).nonneg a)
  · funext a
    exact tendsto_nhds_unique (hE _ a (hg.add hh)) ((hE g a hg).add (hE h a hh))
  · funext b
    exact tendsto_nhds_unique (hE g _ hg) (hgl hg b)

end NuclearCase
