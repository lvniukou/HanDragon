import WithMathlib.Encoding

/-!
The termwise tensor calculation with S e_j. We use the universal property
for balanced biadditive maps into arbitrary abelian groups. A map on S e_j
is represented by a function on S with laws restricted to that left ideal.
-/
namespace Han.Encoding
open Han.Line MulOpposite
universe u v w
variable {B : Type u} [Ring B] {d : ℕ} {Q : Fin (d+1) → Type v}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]
variable (c : Complex B Q) (j : Fin (d+1))
variable {Z : Type w} [AddCommGroup Z]

structure Balanced (p : (∀ i, Q i) → S B d → Z) : Prop where
  add_left : ∀ x y s, onLayer j s → p (x+y) s = p x s + p y s
  add_right : ∀ x s t, onLayer j s → onLayer j t → p x (s+t) = p x s + p x t
  slide : ∀ x t s, onLayer j s → p (act c x t) s = p x (t * s)

theorem eval_balanced : Balanced c j (fun x s => act c x s j) where
  add_left x y s _ := congrFun (act_add c x y s) j
  add_right x s t _ _ := by
    have h : act c x (s+t) = act c x s + act c x t :=
      add_smul (op s) (op t) (show Total c from x)
    exact congrFun h j
  slide x t s _ := congrFun (act_mul c x t s) j

theorem only_component (x : ∀ i, Q i) (s : S B d) (hs : onLayer j s) :
    Pi.single j (act c x s j) = act c x s := by
  have hx : act c (act c x s) (vertex B j) = act c x s := by
    rw [act_mul, show s * vertex B j = s from hs]
  refine Eq.trans ?_ hx
  funext i
  rw [act_vertex]
  by_cases hi : i = j
  · subst i; simp
  · simp [hi]

theorem balanced_universal (p : (∀ i, Q i) → S B d → Z) (hp : Balanced c j p) :
    ∃! g : Q j →+ Z, ∀ x s, onLayer j s → g (act c x s j) = p x s := by
  have hj : onLayer j (vertex B j) := vertex_idem j
  let g : Q j →+ Z := AddMonoidHom.mk' (fun q => p (Pi.single j q) (vertex B j))
    (by intro x y; rw [Pi.single_add, hp.add_left _ _ _ hj])
  refine ⟨g, ?_, ?_⟩
  · intro x s hs
    change p (Pi.single j (act c x s j)) (vertex B j) = _
    rw [only_component c j x s hs, hp.slide x s _ hj, show s * vertex B j = s from hs]
  · intro f hf
    ext q
    have h := hf (Pi.single j q) _ hj
    simp only [act_vertex, if_true, Pi.single_eq_same] at h
    exact h

/-- After tensoring, right multiplication by an arrow is exactly δ. -/
theorem tensor_differential (i : Fin d) (x : ∀ k, Q k) (s : S B d) :
    act c x (s * arrow B i) i.castSucc = c.δ i (act c x s i.succ) := by
  rw [← act_mul, via_arrow]

end Han.Encoding
