import WithMathlib.Triangular

/-!
# Coinvariants on upper triangular bimodules

In the quotient by commutators every class is represented by the sum of its
diagonal blocks. When A has scalar diagonal corners and is directed by rank,
the diagonal blocks of every commutator in an upper triangular bimodule vanish.
This gives the converse and identifies the functor with the finite direct sum
of these blocks. Only the target needs the support hypothesis in the exactness
test for a pair of maps.
-/

open CategoryTheory TensorProduct MulOpposite Han.Hochschild

noncomputable section
namespace Han.Triangular

attribute [local instance] Han.Hochschild.scalars

universe u v
variable {I : Type v} {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {e : I → A} {rank : I → ℕ} {X Y Z : ModuleCat.{u} (Env k A)}

/-- The canonical quotient map. -/
abbrev quotient (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (X : ModuleCat.{u} (Env k A)) : X →ₗ[k] (coinvariants k A).obj X :=
  (relations k A X).mkQ

theorem map_quotient (f : X ⟶ Y) (x : X) :
    (coinvariants k A).map f (quotient k A X x) = quotient k A Y (f.hom x) := rfl

theorem slide (a : A) (x : X) :
    quotient k A X ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x) =
      quotient k A X (((1 : A) ⊗ₜ[k] op a) • x) := by
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero (relations k A X)).mpr
  exact Submodule.subset_span ⟨a, x, rfl⟩

/-- The linear projector onto a block, with the scalars used by coinvariants. -/
def project (k : Type u) [Field k] [Algebra k A] (e : I → A)
    (X : ModuleCat.{u} (Env k A)) (i j : I) : X →ₗ[k] X where
  toFun x := cut k e i j • x
  map_add' x y := smul_add _ x y
  map_smul' t x := by
    change cut k e i j • (algebraMap k (Env k A) t • x) =
      algebraMap k (Env k A) t • (cut k e i j • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes t (cut k e i j)]

variable [Fintype I]

theorem quotient_diagonal_sum (he : CompleteOrthogonalIdempotents e) (x : X) :
    quotient k A X (∑ i, cut k e i i • x) = quotient k A X x := by
  calc
    _ = ∑ i, quotient k A X ((e i ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := slide (e i) ((e i ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x)
      rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, (he.idem i).eq, one_mul, one_mul, mul_one] at h
      exact h.symm
    _ = quotient k A X x := by
      rw [← map_sum, ← Finset.sum_smul, ← sum_tmul, he.complete]
      exact congrArg (quotient k A X) (one_smul (Env k A) x)

/-- On an allowed block, the two actions contribute equally to each diagonal.
Only the term with all three indices equal can survive. -/
theorem diagonal_actions_block (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i)
    (i : I) (a : A) {u v : I} (huv : rank u ≤ rank v) :
    cut k e i i * (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * cut k e u v =
      cut k e i i * ((1 : A) ⊗ₜ[k] op a) * cut k e u v := by
  simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← op_mul, ← mul_assoc]
  by_cases hui : u = i
  · subst u
    by_cases hvi : v = i
    · subst v
      obtain ⟨t, ht⟩ := hs i a
      rw [(he.idem i).eq, ht, op_smul, smul_tmul]
    · have hz : e v * a * e i = 0 := by
        by_contra hn
        exact (not_lt_of_ge huv) (hb hvi a hn)
      rw [he.ortho hvi, hz, op_zero, tmul_zero, tmul_zero]
  · rw [he.ortho (Ne.symm hui), zero_tmul]
    by_cases hvi : v = i
    · subst v
      have hz : e i * a * e u = 0 := by
        by_contra hn
        exact (not_lt_of_ge huv) (hb (Ne.symm hui) a hn)
      rw [hz, zero_tmul]
    · rw [he.ortho hvi, op_zero, tmul_zero]

theorem diagonal_actions (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i)
    (hx : Up k e rank X) (i : I) (a : A) (x : X) :
    cut k e i i • ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x) =
      cut k e i i • (((1 : A) ⊗ₜ[k] op a) • x) := by
  rw [← sum_cut_smul he x]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : cut k e u v • x = 0
  · simp only [h, smul_zero]
  simp only [← mul_smul, ← mul_assoc, diagonal_actions_block he hb hs i a (hx u v x h)]

theorem relations_le_ker (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i)
    (hx : Up k e rank X) (i : I) :
    relations k A X ≤ LinearMap.ker (project k e X i i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, x, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  exact diagonal_actions he hb hs hx i a x

/-- An element is zero in coinvariants if and only if all diagonal blocks vanish. -/
theorem quotient_eq_zero_iff (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i)
    (hx : Up k e rank X) (x : X) :
    quotient k A X x = 0 ↔ ∀ i, cut k e i i • x = 0 := by
  constructor
  · intro h i
    exact (relations_le_ker he hb hs hx i) ((Submodule.Quotient.mk_eq_zero _).mp h)
  · intro h
    rw [← quotient_diagonal_sum he x, Finset.sum_eq_zero (fun i _ => h i), map_zero]

/-- Mono preservation requires the support condition only on the codomain. -/
theorem coinvariants_map_mono (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i)
    (f : X ⟶ Y) [Mono f] (hy : Up k e rank Y) :
    Mono ((coinvariants k A).map f) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro q
  obtain ⟨x, rfl⟩ := (relations k A X).mkQ_surjective q
  intro h
  change quotient k A Y (f.hom x) = 0 at h
  apply (quotient_eq_zero_iff he hb hs (up_of_mono f hy) x).mpr
  intro i
  apply (ModuleCat.mono_iff_injective f).mp inferInstance
  change f.hom _ = f.hom 0
  rw [map_smul, map_zero]
  exact (quotient_eq_zero_iff he hb hs hy _).mp h i

/-- Exactness on a pair of maps. After taking a representative, project it onto
the diagonal to obtain an actual cycle and then use the original exactness. -/
theorem coinvariants_map_exact (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hz : Up k e rank Z) (hex : Function.Exact f g) :
    Function.Exact ((coinvariants k A).map f) ((coinvariants k A).map g) := by
  intro q
  obtain ⟨y, rfl⟩ := (relations k A Y).mkQ_surjective q
  constructor
  · intro h
    change quotient k A Z (g.hom y) = 0 at h
    have hg : g.hom (∑ i, cut k e i i • y) = 0 := by
      simp only [map_sum, map_smul]
      exact Finset.sum_eq_zero fun i _ => (quotient_eq_zero_iff he hb hs hz _).mp h i
    obtain ⟨x, hx⟩ := (hex _).mp hg
    refine ⟨quotient k A X x, ?_⟩
    change quotient k A Y (f.hom x) = quotient k A Y y
    change f.hom x = _ at hx
    rw [hx, quotient_diagonal_sum he y]
  · rintro ⟨t, ht⟩
    rw [← ht]
    obtain ⟨x, rfl⟩ := (relations k A X).mkQ_surjective t
    change quotient k A Z (g.hom (f.hom x)) = 0
    have h : g.hom (f.hom x) = 0 := hex.apply_apply_eq_zero x
    rw [h, map_zero]

end Han.Triangular
