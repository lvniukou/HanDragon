import WithMathlib.Frame
import WithMathlib.Jacobson

/-!
## 有向的标量角与根的幂

在完备正交幂等元之间插入 1 = ∑ i, e i。根元素的同点角为零，
而异点非零角严格增加秩。因此长度为 m 的根元素乘积只能连接
秩差至少为 m 的两个顶点。
-/

namespace Han.Quiver

variable {I B k : Type*} [Fintype I] [Ring B] [Field k]
  {e : I → B} {rank : I → ℕ} {n : ℕ}

/-- 当终点的秩太小时，相应的有序乘积角为零。 -/
theorem radical_product_corner_zero (he : CompleteOrthogonalIdempotents e)
    (φ : ∀ i, (he.idem i).Corner ≃+* k) (hb : Ranked e rank)
    (xs : List B) (hx : ∀ x ∈ xs, x ∈ Ring.jacobson B)
    (i j : I) (h : rank j < rank i + xs.length) :
    e i * xs.prod * e j = 0 := by
  induction xs generalizing i with
  | nil =>
    have hne : i ≠ j := by
      intro hij
      subst j
      simp at h
    rw [List.prod_nil, mul_one, he.ortho hne]
  | cons x xs ih =>
    rw [List.length_cons] at h
    have hx₀ := hx x (by simp)
    have ht : ∀ y ∈ xs, y ∈ Ring.jacobson B :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons, ← mul_assoc (e i) x xs.prod]
    calc
      _ = e i * x * (∑ t, e t) * xs.prod * e j := by rw [he.complete, mul_one]
      _ = ∑ t, e i * x * e t * xs.prod * e j := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        by_cases hz : e i * x * e t = 0
        · rw [hz, zero_mul, zero_mul]
        have hne : i ≠ t := by
          intro hit
          subst t
          exact hz (radical_corner_zero (he.idem i) (φ i) hx₀)
        have hlt := hb hne x hz
        rw [mul_assoc (e i * x) (e t), mul_assoc (e i * x) (e t * xs.prod),
          ih ht t (by omega), mul_zero]

/-- 各顶点的秩均小于 n 时，整个根理想的 n 次幂为零。 -/
theorem directed_radical (he : CompleteOrthogonalIdempotents e)
    (φ : ∀ i, (he.idem i).Corner ≃+* k) (hb : Ranked e rank)
    (bound : ∀ i, rank i < n) : Ring.jacobson B ^ n = ⊥ := by
  rw [eq_bot_iff, Han.Jacobson.pow_le_iff_products]
  intro xs hlen hx
  rw [Ideal.mem_bot]
  calc
    xs.prod = (∑ i, e i) * xs.prod * (∑ j, e j) := by
      rw [he.complete, one_mul, mul_one]
    _ = ∑ i, ∑ j, e i * xs.prod * e j := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact radical_product_corner_zero he φ hb xs hx i j
        (by have := bound j; omega)

theorem directed_radical_four (he : CompleteOrthogonalIdempotents e)
    (φ : ∀ i, (he.idem i).Corner ≃+* k) (hb : Ranked e rank)
    (bound : ∀ i, rank i < 4) : Ring.jacobson B ^ 4 = ⊥ :=
  directed_radical he φ hb bound

end Han.Quiver
