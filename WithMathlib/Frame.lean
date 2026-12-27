import WithMathlib.Quiver

/-!
# 顶点族的正交性、完备性和本原性

对有限基点族，在每层复制同一组正交完备幂等元。所有层的和等于 1，
自然提升到平凡扩张后仍正交完备。标量角条件进一步给出逐点本原性。
-/

namespace Han.Quiver

open Han.Line Han.Girth TrivSqZeroExt
open scoped Han.Line

variable {I B M : Type*} [Ring B] {d r : ℕ} {e : I → B}

section Complete

variable [Fintype I]

theorem complete_points (he : CompleteOrthogonalIdempotents e) :
    CompleteOrthogonalIdempotents (point (d := d) e) where
  idem a := point_idem (a := a) (he.idem a.1)
  ortho := by
    intro a b hne
    apply TrivSqZeroExt.ext <;> funext i
    · by_cases ha : i = a.2
      · by_cases hb : i = b.2
        · have h : a.1 ≠ b.1 := fun h => hne (Prod.ext h (ha.symm.trans hb))
          rw [diag_mul, point_diag, point_diag, if_pos ha, if_pos hb, he.ortho h]
          rfl
        · simp [diag_mul, hb]
      · simp [diag_mul, ha]
    · simp [off_mul]
  complete := by
    apply TrivSqZeroExt.ext <;> funext i
    · simp [fst_sum, Finset.sum_apply, Fintype.sum_prod_type, he.complete]
    · simp [snd_sum, Finset.sum_apply]

variable [AddCommGroup M] [Module (S B d) M] [Module (S B d)ᵐᵒᵖ M]
  [SMulCommClass (S B d) (S B d)ᵐᵒᵖ M]

theorem complete_liftPoints (he : CompleteOrthogonalIdempotents e) :
    CompleteOrthogonalIdempotents (liftPoint (d := d) M e) :=
  (complete_points (d := d) he).map (inlHom (S B d) M)

theorem complete_primitive_liftPoints {K : Type*} [Field K]
    (he : CompleteOrthogonalIdempotents e) (φ : ∀ i, (he.idem i).Corner ≃+* K)
    (hm : Supported B d r M) (hr : 0 < r) :
    CompleteOrthogonalIdempotents (liftPoint (d := d) M e) ∧
    ∀ a : Vertex I d, Corner.Primitive (liftPoint M e a) :=
  ⟨complete_liftPoints he,
    fun a => liftPoint_primitive (e := e) (a := a) hm hr (he.idem a.1) (φ a.1)⟩

end Complete

private theorem nonzero_intertwiner {R : Type*} [Ring R] {f g x y : R}
    (hf : IsIdempotentElem f) (hne : f ≠ 0) (hx : x * y = f) (hy : y * x = g) :
    f * x * g ≠ 0 := by
  intro hz
  have h : f * x * g * y = f := by
    calc
      _ = f * x * (y * x) * y := by rw [hy]
      _ = f * (x * y) * (x * y) := by simp only [mul_assoc]
      _ = f := by rw [hx, hf.eq, hf.eq]
  rw [hz, zero_mul] at h
  exact hne h.symm

theorem point_ne_zero (a : Vertex I d) (h : e a.1 ≠ 0) : point e a ≠ 0 := by
  intro hz
  have hdiag := congrArg (fun x : S B d => x.fst a.2) hz
  exact h (by simpa using hdiag)

variable [AddCommGroup M] [Module (S B d) M] [Module (S B d)ᵐᵒᵖ M]

/-- 排除不同顶点幂等元的代数等价。若 x y 和 y x 分别等于两个提升的
幂等元，投影到 S 后两个方向的角都非零，这与层数和秩的约束矛盾。 -/
theorem liftPoint_inequivalent {rank : I → ℕ} (hb : Ranked e rank)
    (he : ∀ i, Corner.Primitive (e i)) {a b : Vertex I d} (hne : a ≠ b) :
    ¬ ∃ x y : A B d M, x * y = liftPoint M e a ∧ y * x = liftPoint M e b := by
  rintro ⟨x, y, hx, hy⟩
  have hx' : x.fst * y.fst = point e a := congrArg fst hx
  have hy' : y.fst * x.fst = point e b := congrArg fst hy
  have hab := old_step hb hne (nonzero_intertwiner
    (point_idem (a := a) (he a.1).1) (point_ne_zero a (he a.1).2.1) hx' hy')
  have hba := old_step hb hne.symm (nonzero_intertwiner
    (point_idem (a := b) (he b.1).1) (point_ne_zero b (he b.1).2.1) hy' hx')
  omega

end Han.Quiver
