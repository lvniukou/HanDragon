import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# 平凡平方零扩张的角环

设 S 是环、M 是 S 双模。若幂等元 e 满足 e M e = 0，则 S ⋉ M 到 S 的投影
在相应角环之间诱导环同构。若底环的角环同构于域，则提升的幂等元本原，
其角环无非零幂零元，故与对偶数环不同构。
-/

namespace Han.Corner

open TrivSqZeroExt

section Projection

variable {S M : Type*} [Ring S] [AddCommGroup M]
  [Module S M] [Module Sᵐᵒᵖ M]

private theorem sandwich {A : Type*} [Ring A] {e : A}
    (he : IsIdempotentElem e) (x : he.Corner) : e * x.1 * e = x.1 := by
  obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
  rw [hl, hr]

theorem fst_idem {e : TrivSqZeroExt S M} (he : IsIdempotentElem e) :
    IsIdempotentElem e.fst :=
  congrArg fst he.eq

theorem inl_idem {f : S} (hf : IsIdempotentElem f) :
    IsIdempotentElem (inl f : TrivSqZeroExt S M) := by
  show (inl f * inl f : TrivSqZeroExt S M) = inl f
  rw [inl_mul_inl, hf.eq]

/-- u 和 v 分别支撑 M 的左右作用。顶点 f 与其中一侧正交即可推出 f M f = 0。 -/
theorem zero_of_support {u v f : S} (hl : ∀ m : M, u • m = m)
    (hr : ∀ m : M, MulOpposite.op v • m = m) (h : f * u = 0 ∨ v * f = 0) :
    ∀ m : M, MulOpposite.op f • (f • m) = 0 := by
  intro m
  rcases h with h | h
  · rw [← hl m, ← mul_smul, h, zero_smul, smul_zero]
  · rw [← hr (f • m), ← mul_smul, ← MulOpposite.op_mul, h, MulOpposite.op_zero, zero_smul]

variable [SMulCommClass S Sᵐᵒᵖ M]

/-- 投影的逆映射为 s ↦ e (s,0) e。允许 e 本身具有非零的 M 分量。 -/
def projection {e : TrivSqZeroExt S M} (he : IsIdempotentElem e)
    (hm : ∀ m : M, e * inr m * e = 0) :
    he.Corner ≃+* (fst_idem he).Corner where
  toFun x := ⟨x.1.fst, x.1.fst, congrArg fst (sandwich he x)⟩
  invFun y := ⟨e * inl y.1 * e, inl y.1, rfl⟩
  left_inv x := Subtype.ext <| by
    change e * inl x.1.fst * e = x.1
    calc
      _ = e * (inl x.1.fst + inr x.1.snd) * e := by
        rw [mul_add, add_mul, hm, add_zero]
      _ = x.1 := by rw [inl_fst_add_inr_snd_eq, sandwich he x]
  right_inv y := Subtype.ext (sandwich (fst_idem he) y)
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- 对自然提升的顶点幂等元，只需在原双模中验证 f M f = 0。 -/
def inlProjection {f : S} (hf : IsIdempotentElem f)
    (hm : ∀ m : M, MulOpposite.op f • (f • m) = 0) :
    (inl_idem (M := M) hf).Corner ≃+* hf.Corner :=
  projection (inl_idem hf) fun m => by
    rw [inl_mul_inr, inr_mul_inl, hm, inr_zero]

end Projection

section Scalars

variable {A K L : Type*} [Ring A] [Field K] [Field L]

/-- 本原幂等元非零，且不能分解为两个非零、双向正交的幂等元之和。 -/
def Primitive (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ a b : A, IsIdempotentElem a → IsIdempotentElem b →
      a * b = 0 → b * a = 0 → e = a + b → a = 0 ∨ b = 0

theorem primitive_of_field {e : A} (he : IsIdempotentElem e)
    (φ : he.Corner ≃+* K) : Primitive e := by
  refine ⟨he, ?_, ?_⟩
  · intro h
    have hu : (1 : he.Corner) = 0 := Subtype.ext h
    exact one_ne_zero (α := K) (by simpa using congrArg φ hu)
  · intro a b ha hb hab hba heq
    let x : he.Corner := ⟨a, (Subsemigroup.mem_corner_iff he).mpr
      ⟨by rw [heq, add_mul, ha.eq, hba, add_zero],
       by rw [heq, mul_add, ha.eq, hab, add_zero]⟩⟩
    let y : he.Corner := ⟨b, (Subsemigroup.mem_corner_iff he).mpr
      ⟨by rw [heq, add_mul, hab, hb.eq, zero_add],
       by rw [heq, mul_add, hba, hb.eq, zero_add]⟩⟩
    have hxy : x * y = 0 := Subtype.ext hab
    have h := congrArg φ hxy
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with hx | hy
    · have hx' : x = 0 := φ.injective (hx.trans (map_zero φ).symm)
      exact .inl (congrArg Subtype.val hx')
    · have hy' : y = 0 := φ.injective (hy.trans (map_zero φ).symm)
      exact .inr (congrArg Subtype.val hy')

theorem nilpotent_eq_zero (φ : A ≃+* K) {x : A} (hx : IsNilpotent x) : x = 0 :=
  φ.injective ((isNilpotent_iff_eq_zero.mp (hx.map φ)).trans (map_zero φ).symm)

theorem dual_has_nonzero_nilpotent (L : Type*) [Field L] :
    ∃ x : DualNumber L, x ≠ 0 ∧ IsNilpotent x := by
  refine ⟨DualNumber.eps, ?_, 2, DualNumber.eps_pow_two⟩
  intro h
  exact one_ne_zero (α := L) (congrArg snd h)

theorem not_equiv_dual (φ : A ≃+* K) : ¬ Nonempty (A ≃+* DualNumber L) := by
  rintro ⟨ψ⟩
  obtain ⟨x, hx, hn⟩ := dual_has_nonzero_nilpotent L
  exact hx (nilpotent_eq_zero (ψ.symm.trans φ) hn)

end Scalars

/-- 对支撑分离的平凡扩张应用上述判据。假设明确给出底环的标量角同构。 -/
theorem lifted_field_corner {S M K L : Type*} [Ring S] [AddCommGroup M]
    [Module S M] [Module Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M] [Field K] [Field L]
    {u v f : S} (hf : IsIdempotentElem f) (φ : hf.Corner ≃+* K)
    (hl : ∀ m : M, u • m = m) (hr : ∀ m : M, MulOpposite.op v • m = m)
    (h : f * u = 0 ∨ v * f = 0) :
    Primitive (inl f : TrivSqZeroExt S M) ∧
    (∀ x : (inl_idem (M := M) hf).Corner, IsNilpotent x → x = 0) ∧
    ¬ Nonempty ((inl_idem (M := M) hf).Corner ≃+* DualNumber L) := by
  let ψ := (inlProjection hf (zero_of_support hl hr h)).trans φ
  exact ⟨primitive_of_field (inl_idem hf) ψ, fun _ => nilpotent_eq_zero ψ, not_equiv_dual ψ⟩

end Han.Corner
