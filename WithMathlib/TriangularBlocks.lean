import WithMathlib.TriangularCoinvariants
import WithMathlib.TriangularProjective

/-!
# The diagonal-block description of coinvariants

The underlying map sends the class of x to the family (eᵢ x eᵢ)ᵢ.
The inverse adds the components and takes their common quotient class.
The coordinate formula is natural in all upper triangular bimodules.
-/

open CategoryTheory TensorProduct MulOpposite Han.Hochschild

noncomputable section
namespace Han.Triangular

attribute [local instance] Han.Hochschild.scalars

universe u v
variable {I : Type v} {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {e : I → A} {rank : I → ℕ} {X Y : ModuleCat.{u} (Env k A)}

/-- The vector space eᵢ X eᵢ. -/
abbrev Block (k : Type u) [Field k] [Algebra k A] (e : I → A)
    (X : ModuleCat.{u} (Env k A)) (i : I) := LinearMap.range (project k e X i i)

variable [Fintype I]

theorem project_on_block (he : CompleteOrthogonalIdempotents e) (i : I)
    (x : Block k e X i) : cut k e i i • x.val = x.val := by
  obtain ⟨_, y, rfl⟩ := x
  change cut k e i i • (cut k e i i • y) = cut k e i i • y
  rw [← mul_smul]
  simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, (he.idem i).eq]

theorem project_off_block (he : CompleteOrthogonalIdempotents e) {i j : I}
    (h : i ≠ j) (x : Block k e X j) : cut k e i i • x.val = 0 := by
  rw [← project_on_block he j x, ← mul_smul]
  simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, he.ortho h, zero_tmul]
  exact zero_smul (Env k A) x.val

theorem project_of_sum (he : CompleteOrthogonalIdempotents e)
    (x : ∀ i, Block k e X i) (i : I) :
    cut k e i i • (∑ j, (x j).val) = (x i).val := by
  rw [Finset.smul_sum, Finset.sum_eq_single i]
  · exact project_on_block he i (x i)
  · intro j _ h
    exact project_off_block he (Ne.symm h) (x j)
  · simp

section Equivalence

variable (he : CompleteOrthogonalIdempotents e) (hb : Quiver.Ranked e rank)
  (hs : ∀ i a, ∃ t : k, e i * a * e i = t • e i) (hx : Up k e rank X)

/-- Descent of the family of diagonal projections. -/
def toBlocks : (coinvariants k A).obj X →ₗ[k] (∀ i, Block k e X i) :=
  (relations k A X).liftQ (LinearMap.pi fun i => (project k e X i i).rangeRestrict) (by
    intro x h
    apply LinearMap.mem_ker.mpr
    funext i
    apply Subtype.ext
    exact relations_le_ker he hb hs hx i h)

theorem toBlocks_quotient (x : X) (i : I) :
    (toBlocks he hb hs hx (quotient k A X x) i).val = cut k e i i • x := rfl

theorem toBlocks_bijective : Function.Bijective (toBlocks he hb hs hx) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro q
    obtain ⟨x, rfl⟩ := (relations k A X).mkQ_surjective q
    intro h
    apply (quotient_eq_zero_iff he hb hs hx x).mpr
    intro i
    exact congrArg Subtype.val (congrFun h i)
  · intro y
    refine ⟨quotient k A X (∑ i, (y i).val), ?_⟩
    funext i
    exact Subtype.ext (project_of_sum he y i)

/-- Coinvariants as the finite family of diagonal blocks. -/
def blockEquiv : (coinvariants k A).obj X ≃ₗ[k] (∀ i, Block k e X i) :=
  LinearEquiv.ofBijective (toBlocks he hb hs hx) (toBlocks_bijective he hb hs hx)

theorem blockEquiv_quotient (x : X) (i : I) :
    (blockEquiv he hb hs hx (quotient k A X x) i).val = cut k e i i • x := rfl

theorem blockEquiv_symm (y : ∀ i, Block k e X i) :
    (blockEquiv he hb hs hx).symm y = quotient k A X (∑ i, (y i).val) := by
  apply (blockEquiv he hb hs hx).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  exact Subtype.ext (project_of_sum he y i).symm

/-- Naturality as an equality of all the block coordinates. -/
theorem blockEquiv_natural (hy : Up k e rank Y) (f : X ⟶ Y)
    (q : (coinvariants k A).obj X) (i : I) :
    (blockEquiv he hb hs hy ((coinvariants k A).map f q) i).val =
      f.hom (blockEquiv he hb hs hx q i).val := by
  obtain ⟨x, rfl⟩ := (relations k A X).mkQ_surjective q
  exact (map_smul f.hom (cut k e i i) x).symm

/-- The direct sum form, valid also for infinite dimensional blocks. -/
def directSumEquiv :
    (coinvariants k A).obj X ≃ₗ[k] DirectSum I (fun i => Block k e X i) :=
  (blockEquiv he hb hs hx).trans
    (DirectSum.linearEquivFunOnFintype k I (fun i => Block k e X i)).symm

end Equivalence

/-- No directedness or scalar-corner assumption is needed if X has no diagonal. -/
theorem coinvariants_zero_of_gap (he : CompleteOrthogonalIdempotents e)
    {d : ℕ} (hd : 0 < d) (hx : Gap k e rank d X) :
    Subsingleton ((coinvariants k A).obj X) := by
  have hz (q : (coinvariants k A).obj X) : q = 0 := by
    obtain ⟨x, rfl⟩ := (relations k A X).mkQ_surjective q
    have h (i : I) : cut k e i i • x = 0 := by
      by_contra hn
      have := hx i i x hn
      omega
    change quotient k A X x = 0
    rw [← quotient_diagonal_sum he x, Finset.sum_eq_zero (fun i _ => h i), map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Han.Triangular
