import WithMathlib.Triangular

/-!
# Enough projectives with prescribed rank support

The sum p of the permitted block projectors acts as the identity on X.
The free module on the elements of X contains a projective summand with
coefficients in R p, for R the enveloping algebra. Directedness implies
q R p = 0 for each forbidden projector q. This gives a surjection from a
projective with the required support, with no minimality requirement.
-/

open CategoryTheory TensorProduct MulOpposite Han.Hochschild

noncomputable section
namespace Han.Triangular

universe u v

/-- A direct sum of copies of R p, one for each element of X. -/
theorem projective_epi_of_idempotent {R : Type u} [Ring R] {X : ModuleCat.{u} R}
    {p : R} (hp : p * p = p) (hx : ∀ x : X, p • x = x) :
    ∃ (P : ModuleCat.{u} R) (f : P ⟶ X), Projective P ∧ Epi f ∧
      ∀ q : R, (∀ r : R, q * r * p = 0) → ∀ y : P, q • y = 0 := by
  let L : (X →₀ R) →ₗ[R] (X →₀ R) := Finsupp.mapRange.linearMap (LinearMap.mulRight R p)
  have hL (s : X →₀ R) (x : X) : L s x = s x * p := rfl
  let P := LinearMap.range L
  have hP : Module.Projective R P := by
    apply Module.Projective.of_split P.subtype L.rangeRestrict
    apply LinearMap.ext
    rintro ⟨_, s, rfl⟩
    apply Subtype.ext
    change L (L s) = L s
    ext x
    rw [hL, hL, mul_assoc, hp]
  let f : P →ₗ[R] X := (Finsupp.linearCombination R (fun x : X => x)).comp P.subtype
  refine ⟨ModuleCat.of R P, ModuleCat.ofHom f, (IsProjective.iff_projective P).mp hP, ?_, ?_⟩
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    refine ⟨L.rangeRestrict (Finsupp.single x 1), ?_⟩
    change Finsupp.linearCombination R (fun x : X => x) (L (Finsupp.single x 1)) = x
    simp only [L, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      LinearMap.mulRight_apply, one_mul, Finsupp.linearCombination_single, hx]
  · intro q hq y
    obtain ⟨s, hs⟩ := (show P from y).property
    apply Subtype.ext
    change q • (show P from y).val = (0 : X →₀ R)
    rw [← hs]
    ext x
    rw [Finsupp.smul_apply, hL, smul_eq_mul, ← mul_assoc, hq, Finsupp.zero_apply]

variable {I : Type v} {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {e : I → A} {rank : I → ℕ} {X Y : ModuleCat.{u} (Env k A)}

/-- A minimum rank difference for a nonzero block. -/
def Gap (k : Type u) [Field k] [Algebra k A] (e : I → A) (rank : I → ℕ)
    (d : ℕ) (X : ModuleCat.{u} (Env k A)) : Prop :=
  ∀ i j (x : X), cut k e i j • x ≠ 0 → rank i + d ≤ rank j

theorem gap_of_mono {d : ℕ} (f : X ⟶ Y) [Mono f] (hy : Gap k e rank d Y) :
    Gap k e rank d X := by
  intro i j x h
  apply hy i j (f.hom x)
  rw [← map_smul]
  exact fun hz => h ((ModuleCat.mono_iff_injective f).mp inferInstance
    (hz.trans (map_zero f.hom).symm))

theorem rank_le (hb : Quiver.Ranked e rank) {i j : I} {a : A}
    (h : e i * a * e j ≠ 0) : rank i ≤ rank j := by
  by_cases hij : i = j
  · exact le_of_eq (congrArg rank hij)
  · exact (hb hij a h).le

theorem cut_mul_cut_zero (hb : Quiver.Ranked e rank) {i j a b : I} {d : ℕ}
    (hij : ¬ rank i + d ≤ rank j) (hab : rank a + d ≤ rank b) (r : Env k A) :
    cut k e i j * r * cut k e a b = 0 := by
  induction r using TensorProduct.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy, zero_add]
  | tmul x y =>
    obtain ⟨z, rfl⟩ := op_surjective y
    simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
    by_cases hl : e i * x * e a = 0
    · rw [hl, zero_tmul]
    by_cases hr : e b * z * e j = 0
    · rw [← mul_assoc (e b) z, hr, op_zero, tmul_zero]
    have := rank_le hb hl
    have := rank_le hb hr
    omega

variable [Fintype I]

/-- The sum of the allowed pairwise orthogonal block projectors. -/
def allowed (k : Type u) [Field k] [Algebra k A] (e : I → A) (rank : I → ℕ) (d : ℕ) :
    Env k A := ∑ i, ∑ j, if rank i + d ≤ rank j then cut k e i j else 0

theorem cut_allowed (k : Type u) [Field k] [Algebra k A]
    (he : CompleteOrthogonalIdempotents e) (rank : I → ℕ) (d : ℕ) (i j : I) :
    cut k e i j * allowed k e rank d =
      if rank i + d ≤ rank j then cut k e i j else 0 := by
  classical
  simp only [allowed, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · split
      · simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
          (he.idem i).eq, (he.idem j).eq]
      · rw [mul_zero]
    · intro b _ hb
      split
      · simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
          he.ortho hb, op_zero, tmul_zero]
      · rw [mul_zero]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    split
    · simp only [cut, Algebra.TensorProduct.tmul_mul_tmul, he.ortho (Ne.symm ha), zero_tmul]
    · rw [mul_zero]
  · simp

theorem allowed_idem (k : Type u) [Field k] [Algebra k A]
    (he : CompleteOrthogonalIdempotents e) (rank : I → ℕ) (d : ℕ) :
    allowed k e rank d * allowed k e rank d = allowed k e rank d := by
  conv_lhs => lhs; unfold allowed
  simp only [Finset.sum_mul]
  conv_rhs => unfold allowed
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i h
    rw [cut_allowed k he, if_pos h]
  · rw [zero_mul]

theorem allowed_smul (he : CompleteOrthogonalIdempotents e) {d : ℕ}
    (hx : Gap k e rank d X) (x : X) : allowed k e rank d • x = x := by
  simp only [allowed, Finset.sum_smul]
  refine Eq.trans ?_ (sum_cut_smul he x)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · rename_i h
    rw [zero_smul (Env k A) x]
    exact (not_ne_iff.mp (mt (hx i j x) h)).symm

theorem gap_projective_epi (he : CompleteOrthogonalIdempotents e)
    (hb : Quiver.Ranked e rank) {d : ℕ} (hx : Gap k e rank d X) :
    ∃ (P : ModuleCat.{u} (Env k A)) (f : P ⟶ X), Projective P ∧ Epi f ∧ Gap k e rank d P := by
  obtain ⟨P, f, hp, hf, h⟩ := projective_epi_of_idempotent (allowed_idem k he rank d)
    (allowed_smul he hx)
  refine ⟨P, f, hp, hf, ?_⟩
  intro i j x hne
  by_contra hij
  apply hne
  apply h
  intro r
  simp only [allowed, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  split
  · exact cut_mul_cut_zero hb hij (by assumption) r
  · rw [mul_zero]

theorem projective_epi (he : CompleteOrthogonalIdempotents e) (hb : Quiver.Ranked e rank)
    (hx : Up k e rank X) :
    ∃ (P : ModuleCat.{u} (Env k A)) (f : P ⟶ X), Projective P ∧ Epi f ∧ Up k e rank P :=
  gap_projective_epi he hb (d := 0) hx

end Han.Triangular
