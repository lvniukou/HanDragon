import Han.Girth
import WithMathlib.Line
import WithMathlib.Corner
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# 从系数环的非零角到扩张箭图的围长

顶点为 (b,i)。先将 e b 放在 S 的第 i 个对角坐标，再自然提升到 A = S ⋉ M。
若两个不同顶点之间的角非零，则同层按基图的秩严格上升，或降一层，
或从第 0 层跳到第 r 层及以上。这里允许降层时同时改变基点。
-/

namespace Han.Quiver

open Han.Line Han.Girth MulOpposite TrivSqZeroExt
open scoped Han.Line

variable {I B : Type*} [Ring B] {d r : ℕ}
variable {e : I → B} {rank : I → ℕ} {a b : Vertex I d}

/-- 这个条件约束所有非零的异点角，因而也适用于基图中的复合路径。 -/
def Ranked (e : I → B) (rank : I → ℕ) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ∀ x : B, e i * x * e j ≠ 0 → rank i < rank j

/-- 在第 i 层放置基点幂等元。 -/
def point (e : I → B) (a : Vertex I d) : S B d :=
  inl (Pi.single a.2 (e a.1))

@[simp] theorem point_diag (e : I → B) (a : Vertex I d) (i : Fin (d + 1)) :
    (point e a).fst i = if i = a.2 then e a.1 else 0 := Pi.single_apply _ _ _

@[simp] theorem point_off (e : I → B) (a : Vertex I d) (i : Fin d) :
    (point e a).snd i = 0 := rfl

theorem point_idem (he : IsIdempotentElem (e a.1)) : IsIdempotentElem (point e a) := by
  show point e a * point e a = point e a
  apply TrivSqZeroExt.ext <;> funext i
  · by_cases h : i = a.2 <;> simp [diag_mul, h, he.eq]
  · simp [off_mul]

theorem point_mul_vertex (e : I → B) (a : Vertex I d) :
    point e a * vertex B a.2 = point e a := by
  apply TrivSqZeroExt.ext <;> funext i
  · by_cases h : i = a.2 <;> simp [diag_mul, h]
  · simp [off_mul]

theorem vertex_mul_point (e : I → B) (a : Vertex I d) :
    vertex B a.2 * point e a = point e a := by
  apply TrivSqZeroExt.ext <;> funext i
  · by_cases h : i = a.2 <;> simp [diag_mul, h]
  · simp [off_mul]

/-- 用同一个顶点从两侧截取后，只剩所在层的基点角。 -/
theorem point_cut (e : I → B) (a : Vertex I d) (x : S B d) :
    point e a * x * point e a =
      inl (Pi.single a.2 (e a.1 * x.fst a.2 * e a.1)) := by
  apply TrivSqZeroExt.ext <;> funext i
  · by_cases h : i = a.2 <;> simp [diag_mul, h]
  · by_cases h : i.succ = a.2
    · have hn : i.castSucc ≠ a.2 := by
        rw [← h]
        intro hi
        have := congrArg Fin.val hi
        simp at this
      simp [off_mul, hn]
    · simp [off_mul, h]

/-- S 中点角的坐标同构。 -/
def pointEquiv (he : IsIdempotentElem (e a.1)) :
    (point_idem (e := e) (a := a) he).Corner ≃+* he.Corner where
  toFun x := ⟨x.1.fst a.2, by
    obtain ⟨s, hs⟩ := x.2
    refine ⟨s.fst a.2, ?_⟩
    change point e a * s * point e a = x.1 at hs
    rw [← hs, point_cut]
    simp⟩
  invFun y := ⟨inl (Pi.single a.2 y.1), by
    obtain ⟨t, ht⟩ := y.2
    refine ⟨inl (Pi.single a.2 t), ?_⟩
    change e a.1 * t * e a.1 = y.1 at ht
    change point e a * inl (Pi.single a.2 t) * point e a = inl (Pi.single a.2 y.1)
    rw [point_cut]
    simp [ht]⟩
  left_inv x := Subtype.ext <| by
    change (inl (Pi.single a.2 (x.1.fst a.2)) : S B d) = x.1
    obtain ⟨s, hs⟩ := x.2
    change point e a * s * point e a = x.1 at hs
    rw [← hs, point_cut]
    simp
  right_inv y := Subtype.ext <| by
    change (inl (Pi.single a.2 y.1) : S B d).fst a.2 = y.1
    simp
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- 旧角的对角坐标只能同层。箭坐标 i 的两端只能是 i+1 和 i。 -/
theorem old_step (hb : Ranked e rank) (hne : a ≠ b) {x : S B d}
    (hx : point e a * x * point e b ≠ 0) :
    (a.2.val = b.2.val ∧ rank a.1 < rank b.1) ∨ a.2.val = b.2.val + 1 := by
  by_cases hd : a.2.val = b.2.val + 1
  · exact .inr hd
  left
  by_contra hbad
  apply hx
  apply TrivSqZeroExt.ext <;> funext i
  · by_cases ha : i = a.2
    · by_cases hi : i = b.2
      · have heq : a.2 = b.2 := ha.symm.trans hi
        have hbase : a.1 ≠ b.1 := fun h => hne (Prod.ext h heq)
        have hz : e a.1 * x.fst i * e b.1 = 0 := by
          by_contra h
          exact hbad ⟨congrArg Fin.val heq, hb hbase _ h⟩
        rw [diag_mul, diag_mul, point_diag, point_diag, if_pos ha, if_pos hi, hz]
        rfl
      · simp [diag_mul, hi]
    · simp [diag_mul, ha]
  · by_cases ha : i.succ = a.2
    · have hi : i.castSucc ≠ b.2 := by
        intro h
        apply hd
        rw [← ha, ← h]
        rfl
      simp [off_mul, hi]
    · simp [off_mul, ha]

/-- M 的左支撑只在第 0 层，右支撑只在第 r 层及以上。 -/
structure Supported (B : Type*) [Ring B] (d r : ℕ) (M : Type*) [AddCommGroup M]
    [Module (S B d) M] [Module (S B d)ᵐᵒᵖ M] : Prop where
  left : ∀ i : Fin (d + 1), i ≠ 0 → ∀ m : M, vertex B i • m = 0
  right : ∀ i : Fin (d + 1), i.val < r → ∀ m : M, op (vertex B i) • m = 0

variable {M : Type*} [AddCommGroup M]
  [Module (S B d) M] [Module (S B d)ᵐᵒᵖ M]

theorem new_step (hm : Supported B d r M) {m : M}
    (hx : op (point e b) • (point e a • m) ≠ 0) :
    a.2.val = 0 ∧ r ≤ b.2.val := by
  constructor
  · by_contra hn
    have hz : point e a • m = 0 := by
      calc
        _ = (point e a * vertex B a.2) • m := by rw [point_mul_vertex]
        _ = 0 := by rw [mul_smul, hm.left _ (fun h => hn (congrArg Fin.val h)), smul_zero]
    exact hx (by rw [hz, smul_zero])
  · by_contra hn
    apply hx
    calc
      _ = op (vertex B b.2 * point e b) • (point e a • m) := by rw [vertex_mul_point]
      _ = 0 := by rw [op_mul, mul_smul, hm.right _ (Nat.lt_of_not_ge hn), smul_zero]

abbrev A (B : Type*) (d : ℕ) (M : Type*) := TrivSqZeroExt (S B d) M

def liftPoint (M : Type*) [Zero M] (e : I → B) (a : Vertex I d) : A B d M :=
  inl (point e a)

theorem liftPoint_idem (he : IsIdempotentElem (e a.1)) :
    IsIdempotentElem (liftPoint M e a) := by
  show (inl (point e a) * inl (point e a) : A B d M) = inl (point e a)
  rw [inl_mul_inl, (point_idem he).eq]

/-- 非对角的非零 A-角关系。这个关系可以比实际的箭支撑更大。 -/
def Edge (M : Type*) [AddCommGroup M] [Module (S B d) M] [Module (S B d)ᵐᵒᵖ M]
    (e : I → B) (a b : Vertex I d) : Prop :=
  a ≠ b ∧ ∃ x : A B d M, liftPoint M e a * x * liftPoint M e b ≠ 0

theorem edge_layered (hb : Ranked e rank) (hm : Supported B d r M) :
    Layered (Edge (d := d) M e) (fun a => a.2.val) (fun a => rank a.1) r := by
  intro a b h
  obtain ⟨hne, x, hx⟩ := h
  by_cases hz : point e a * x.fst * point e b = 0
  · right
    right
    apply new_step (e := e) (a := a) (b := b) hm (m := x.snd)
    intro hzero
    apply hx
    apply TrivSqZeroExt.ext
    · exact hz
    · simp [liftPoint, hzero]
  · exact (old_step hb hne hz).imp_right Or.inl

theorem corner_girth (hb : Ranked e rank) (hm : Supported B d r M) :
    GirthAtLeast (Edge (d := d) M e) (r + 1) :=
  layered_girth (edge_layered hb hm)

/-- 任意由上述非零异点角支持的箭关系都满足同一个围长下界。 -/
theorem arrow_girth (hb : Ranked e rank) (hm : Supported B d r M)
    {E : Vertex I d → Vertex I d → Prop} (hE : ∀ ⦃a b⦄, E a b → Edge M e a b) :
    GirthAtLeast E (r + 1) :=
  (corner_girth hb hm).subgraph hE

/-- 当 r > 0 时，M 在任何相同顶点之间都没有分量。 -/
theorem point_module_zero (hm : Supported B d r M) (hr : 0 < r)
    (e : I → B) (a : Vertex I d) (m : M) :
    op (point e a) • (point e a • m) = 0 := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := new_step hm h
  omega

variable [SMulCommClass (S B d) (S B d)ᵐᵒᵖ M]

/-- 扩张 A 中的点角经投影和取坐标，同构于 B 中相应的基点角。 -/
def liftPointEquiv (hm : Supported B d r M) (hr : 0 < r)
    (he : IsIdempotentElem (e a.1)) :
    (liftPoint_idem (M := M) (e := e) (a := a) he).Corner ≃+* he.Corner :=
  (Corner.inlProjection (point_idem (a := a) (e := e) he)
    (point_module_zero hm hr e a)).trans (pointEquiv (e := e) (a := a) he)

theorem liftPoint_primitive {K : Type*} [Field K] (hm : Supported B d r M) (hr : 0 < r)
    (he : IsIdempotentElem (e a.1)) (φ : he.Corner ≃+* K) :
    Corner.Primitive (liftPoint M e a) :=
  Corner.primitive_of_field _ ((liftPointEquiv (e := e) (a := a) hm hr he).trans φ)

/-- 若一个角是域，则这个角不能含有非零 Jacobson 根分量。
若 f x f 在角中可逆，则它的角内左逆 y 满足 y x f = f。
根的左逆判据却要求 1 - y x 左可逆，矛盾。 -/
theorem radical_corner_zero {R K : Type*} [Ring R] [Field K] {f x : R}
    (hf : IsIdempotentElem f) (φ : hf.Corner ≃+* K) (hx : x ∈ Ring.jacobson R) :
    f * x * f = 0 := by
  by_contra hne
  let t : hf.Corner := ⟨f * x * f, x, rfl⟩
  have ht : φ t ≠ 0 := by
    intro h
    have ht' : t = 0 := φ.injective (h.trans (map_zero φ).symm)
    exact hne (congrArg Subtype.val ht')
  let y := φ.symm (φ t)⁻¹
  have hyt : y * t = 1 := by
    apply φ.injective
    rw [map_mul, map_one, show φ y = (φ t)⁻¹ from φ.apply_symm_apply _, inv_mul_cancel₀ ht]
  have hy : y.1 * x * f = f := by
    have h : y.1 * (f * x * f) = f := congrArg Subtype.val hyt
    rw [← mul_assoc, ← mul_assoc, ((Subsemigroup.mem_corner_iff hf).mp y.2).2] at h
    exact h
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hx
  obtain ⟨z, hz⟩ := hx (-y.1)
  rw [Ideal.mem_bot, sub_eq_zero] at hz
  have hz' : z * (-y.1 * x + 1) = 1 := by rw [mul_add, mul_one, ← mul_assoc, hz]
  have hk : (-y.1 * x + 1) * f = 0 := by
    rw [add_mul, one_mul, neg_mul, neg_mul, hy, neg_add_cancel]
  have hf0 : f = 0 := by
    calc
      _ = (1 : R) * f := (one_mul _).symm
      _ = z * (-y.1 * x + 1) * f := by rw [hz']
      _ = 0 := by rw [mul_assoc, hk, mul_zero]
  exact hne (by rw [hf0, zero_mul, zero_mul])

/-- 对给定的一族幂等元，按 J/J² 定义箭的支撑。这里没有预先排除自环。 -/
def GabrielArrow (e : I → B) (a b : Vertex I d) : Prop :=
  ∃ x : A B d M, x ∈ Ring.jacobson (A B d M) ∧
    liftPoint M e a * x * liftPoint M e b ∉ Ring.jacobson (A B d M) ^ 2

/-- 若所有基点角同构于标量域，则每条箭确实位于一个非零的异点角中。 -/
theorem gabriel_subgraph {K : Type*} [Field K] (hm : Supported B d r M) (hr : 0 < r)
    (he : ∀ i, IsIdempotentElem (e i)) (φ : ∀ i, (he i).Corner ≃+* K)
    (h : GabrielArrow (M := M) e a b) : Edge M e a b := by
  obtain ⟨x, hx, hJ⟩ := h
  have hne : liftPoint M e a * x * liftPoint M e b ≠ 0 := by
    intro hz
    apply hJ
    rw [hz]
    exact zero_mem _
  refine ⟨?_, x, hne⟩
  intro hab
  subst b
  exact hne (radical_corner_zero _
    ((liftPointEquiv (e := e) (a := a) hm hr (he a.1)).trans (φ a.1)) hx)

/-- 从真实环根的商 J/J² 的支撑直接得到非空闭路的长度下界。 -/
theorem gabriel_girth {K : Type*} [Field K] (hb : Ranked e rank)
    (hm : Supported B d r M) (hr : 0 < r)
    (he : ∀ i, IsIdempotentElem (e i)) (φ : ∀ i, (he i).Corner ≃+* K) :
    GirthAtLeast (GabrielArrow (M := M) (d := d) e) (r + 1) :=
  arrow_girth hb hm fun _ _ h => gabriel_subgraph hm hr he φ h

end Han.Quiver
