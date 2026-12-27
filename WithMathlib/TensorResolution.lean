import WithMathlib.Balance
import WithMathlib.Projective

/-!
Tensoring the finite projective resolution. These results use the actual
submodules S e_i and their linear boundary maps. No choice of presentation
of a noncommutative tensor product is needed.
-/
namespace Han.Encoding
open Han.Line
universe u v w
variable {B : Type u} [Ring B] {d : ℕ} {Q : Fin (d+1) → Type v}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]
variable (c : Complex B Q) (j : Fin (d+1))
variable {Z : Type w} [AddCommGroup Z]

structure Pairing (p : (∀ i, Q i) → layer B j → Z) : Prop where
  add_left : ∀ x y s, p (x+y) s = p x s + p y s
  add_right : ∀ x s t, p x (s+t) = p x s + p x t
  slide : ∀ x (t : S B d) s, p (act c x t) s = p x (t • s)

def pure (x : ∀ i, Q i) (s : layer B j) : Q j := act c x s.val j

theorem pure_balanced : Pairing c j (pure c j) where
  add_left x y s := (eval_balanced c j).add_left x y s.val s.property
  add_right x s t := (eval_balanced c j).add_right x s.val t.val s.property t.property
  slide x t s := (eval_balanced c j).slide x t s.val s.property

theorem pure_surjective (q : Q j) : ∃ x s, pure c j x s = q := by
  refine ⟨Pi.single j q, ⟨vertex B j, vertex_idem j⟩, ?_⟩
  simp [pure, act_vertex]

theorem tensor_universal (p : (∀ i, Q i) → layer B j → Z) (hp : Pairing c j p) :
    ∃! g : Q j →+ Z, ∀ x s, g (pure c j x s) = p x s := by
  let f := fun (x : ∀ i, Q i) (s : S B d) => p x (projectLayer B j s)
  have hf : Balanced c j f := {
    add_left x y s _ := hp.add_left x y _
    add_right x s t _ _ := by simp only [f, map_add, hp.add_right]
    slide x t s _ := by
      change p (act c x t) _ = p x (projectLayer B j (t • s))
      rw [hp.slide, map_smul] }
  obtain ⟨g,hg,_⟩ := balanced_universal c j f hf
  have h : ∀ x s, g (pure c j x s) = p x s := by
    intro x s
    exact (hg x s.val s.property).trans (congrArg (p x) (Subtype.ext s.property))
  refine ⟨g,h,?_⟩
  intro g' h'
  ext q
  obtain ⟨x,s,rfl⟩ := pure_surjective c j q
  rw [h',h]

/-- δ is the unique homomorphism induced by the actual resolution boundary. -/
theorem induced_boundary (i : Fin d) :
    ∃! f : Q i.succ →+ Q i.castSucc, (∀ x s,
        f (pure c i.succ x s) = pure c i.castSucc x (boundary B i s)) ∧
      ∀ q, f q = c.δ i q := by
  let f : Q i.succ →+ Q i.castSucc := AddMonoidHom.mk' (c.δ i) (c.add i)
  have h : ∀ x s, f (pure c i.succ x s) = pure c i.castSucc x (boundary B i s) :=
    fun x s => (tensor_differential c i x s.val).symm
  refine ⟨f, ⟨h, fun _ => rfl⟩, ?_⟩
  intro g hg
  ext q
  obtain ⟨x,s,rfl⟩ := pure_surjective c i.succ q
  rw [hg.1, h]

theorem induced_iff (i : Fin d) (f : Q i.succ →+ Q i.castSucc) :
    (∀ x s, f (pure c i.succ x s) = pure c i.castSucc x (boundary B i s)) ↔
      ∀ q, f q = c.δ i q := by
  constructor
  · intro h q
    obtain ⟨x,s,rfl⟩ := pure_surjective c i.succ q
    rw [h]
    exact tensor_differential c i x s.val
  · intro h x s
    rw [h]
    exact (tensor_differential c i x s.val).symm

open TrivSqZeroExt MulOpposite
def constDiag (b : B) : S B d := inl (fun _ => b)

theorem constDiag_commutes (b : B) (i : Fin (d+1)) :
    vertex B i * constDiag b = constDiag b * vertex B i := by
  apply TrivSqZeroExt.ext <;> funext t
  · by_cases h : t = i <;> simp [diag_mul, constDiag,h]
  · simp [off_mul, constDiag]

theorem arrow_commutes (b : B) (i : Fin d) :
    arrow B i * constDiag b = constDiag b * arrow B i := by
  apply TrivSqZeroExt.ext <;> funext t
  · simp [diag_mul, constDiag]
  · by_cases h : t = i <;> simp [off_mul, constDiag,h]

def layerRight (s : layer B j) (b : B) : layer B j :=
  ⟨s.val * constDiag b, by
    change s.val * constDiag b * vertex B j = s.val * constDiag b
    rw [mul_assoc, ← constDiag_commutes, ← mul_assoc, show s.val * vertex B j = s.val from s.property]⟩

theorem boundary_right (i : Fin d) (s : layer B i.succ) (b : B) :
    boundary B i (layerRight i.succ s b) =
      layerRight i.castSucc (boundary B i s) b := by
  apply Subtype.ext
  change s.val * constDiag b * arrow B i = s.val * arrow B i * constDiag b
  rw [mul_assoc, mul_assoc, arrow_commutes]

theorem pure_right (x : ∀ i, Q i) (s : layer B j) (b : B) :
    pure c j x (layerRight j s b) = op b • pure c j x s := by
  change act c x (s.val * constDiag b) j = op b • act c x s.val j
  rw [← act_mul]
  have hz : weight (constDiag (d := d) b) j = 0 := by
    cases j using Fin.lastCases <;> simp [weight, constDiag]
  simp only [act, hz, op_zero, zero_smul, add_zero]
  rfl

theorem pure_left [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)]
    (x : ∀ i, Q i) (s : layer B j) (b : B) :
    pure c j (b • x) s = b • pure c j x s :=
  congrFun (act_comm c b x s.val).symm j

end Han.Encoding
