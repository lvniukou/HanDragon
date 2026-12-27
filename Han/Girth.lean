import Std

/-!
# Directed girth of a layered quiver

Only the support of the arrows matters here. The length counts arrows, and
vertices may repeat. Thus the bound for nonempty closed walks also bounds
the length of each simple directed cycle.
-/

namespace Han.Girth

universe u

variable {V : Type u} {E F : V → V → Prop} {x y z : V} {n r k : Nat}

/-- There is a directed walk of exactly `n` arrows from `x` to `y`. -/
inductive Walk (E : V → V → Prop) : V → V → Nat → Prop where
  | nil (x : V) : Walk E x x 0
  | cons {x y z : V} {n : Nat} :
      E x y → Walk E y z n → Walk E x z (n + 1)

/-- The empty walk is excluded even at a vertex with no incident arrows. -/
def ClosedWalk (E : V → V → Prop) (n : Nat) : Prop :=
  0 < n ∧ ∃ x, Walk E x x n

/-- This formulation also applies to an acyclic graph. -/
def GirthAtLeast (E : V → V → Prop) (k : Nat) : Prop :=
  ∀ ⦃n : Nat⦄, ClosedWalk E n → k ≤ n

theorem Walk.mono (p : Walk E x y n) (h : ∀ ⦃a b⦄, E a b → F a b) :
    Walk F x y n := by
  induction p with
  | nil a => exact .nil a
  | cons e _ ih => exact .cons (h e) ih

/-- Deleting arrows, for instance when passing to the actual arrow support,
cannot introduce a shorter cycle. -/
theorem GirthAtLeast.subgraph (hg : GirthAtLeast E k)
    (h : ∀ ⦃a b⦄, F a b → E a b) : GirthAtLeast F k := by
  intro m hm
  obtain ⟨hpos, a, p⟩ := hm
  exact hg ⟨hpos, a, p.mono h⟩

theorem Walk.snoc (p : Walk E x y n) (e : E y z) : Walk E x z (n + 1) := by
  induction p with
  | nil a => exact .cons e (.nil z)
  | cons f _ ih => exact .cons f (ih e)

theorem Walk.reverse (p : Walk E x y n) : Walk (fun a b => E b a) y x n := by
  induction p with
  | nil a => exact .nil a
  | cons e _ ih => exact ih.snoc e

/-- The opposite convention for the direction of arrows yields the same bound. -/
theorem GirthAtLeast.opposite (hg : GirthAtLeast E k) :
    GirthAtLeast (fun a b => E b a) k := by
  intro m hm
  obtain ⟨hpos, a, p⟩ := hm
  exact hg ⟨hpos, a, p.reverse⟩

/-- Horizontal arrows strictly increase the internal rank. Other arrows
drop one layer or go from layer zero to a layer of index at least `r`. -/
def Layered (E : V → V → Prop) (layer rank : V → Nat) (r : Nat) : Prop :=
  ∀ ⦃a b⦄, E a b →
    (layer a = layer b ∧ rank a < rank b) ∨
    layer a = layer b + 1 ∨
    (layer a = 0 ∧ r ≤ layer b)

variable {layer rank : V → Nat}

/-- Every walk loses at most one layer per arrow. -/
theorem Walk.layer_bound (p : Walk E x y n) (h : Layered E layer rank r) :
    layer x ≤ layer y + n := by
  induction p with
  | nil a => exact Nat.le_refl _
  | cons e _ ih =>
    rcases h e with he | he | he <;> omega

/-- The two walks and the intervening arrow witness a jump on a walk of
the prescribed length, including a possible jump at either end. -/
def HasJump (E : V → V → Prop) (layer : V → Nat) (r : Nat)
    (x y : V) (n : Nat) : Prop :=
  ∃ (a b : V) (s t : Nat), Walk E x a s ∧ E a b ∧ Walk E b y t ∧
    layer a = 0 ∧ r ≤ layer b ∧ n = s + 1 + t

/-- Without a jump, a nonempty walk either descends or strictly increases
the rank within its starting layer. -/
theorem Walk.jump_or_progress (p : Walk E x y n) (h : Layered E layer rank r) :
    HasJump E layer r x y n ∨ layer y < layer x ∨
    (layer x = layer y ∧ rank x < rank y) ∨ (x = y ∧ n = 0) := by
  induction p with
  | nil a => exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  | @cons a b c m e q ih =>
    rcases ih with hj | hp
    · obtain ⟨u, v, s, t, p₁, f, p₂, hu, hv, hm⟩ := hj
      exact .inl ⟨u, v, s + 1, t, .cons e p₁, f, p₂, hu, hv, by omega⟩
    · rcases h e with he | he | ⟨ha, hb⟩
      · right
        rcases hp with hd | hr | ⟨rfl, _⟩
        · exact .inl (by omega)
        · exact .inr (.inl (by omega))
        · exact .inr (.inl he)
      · right
        left
        rcases hp with hd | hr | ⟨rfl, _⟩ <;> omega
      · exact .inl ⟨a, b, 0, m, .nil a, e, q, ha, hb, by omega⟩

theorem Walk.closed_has_jump (p : Walk E x x n) (hn : 0 < n)
    (h : Layered E layer rank r) : HasJump E layer r x x n := by
  rcases p.jump_or_progress h with hj | hd | hr | hz
  · exact hj
  · omega
  · omega
  · omega

/-- Count the descent before and after a chosen jump. This avoids assuming
that the given base vertex lies in layer zero. -/
theorem layered_girth (h : Layered E layer rank r) : GirthAtLeast E (r + 1) := by
  intro m hm
  obtain ⟨hpos, a, p⟩ := hm
  obtain ⟨u, v, s, t, p₁, _, p₂, hu, hv, heq⟩ := p.closed_has_jump hpos h
  have h₁ := p₁.layer_bound h
  have h₂ := p₂.layer_bound h
  omega

section Product

variable {B : Type u} {d : Nat}

/-- Vertices of the product of a base quiver with layers `0,…,d`. -/
abbrev Vertex (B : Type u) (d : Nat) := B × Fin (d + 1)

/-- Old arrows are copies of base arrows and vertical steps with fixed
base vertex. The additional relation records the new arrows. -/
def ProductArrow (base : B → B → Prop)
    (extra : Vertex B d → Vertex B d → Prop) (a b : Vertex B d) : Prop :=
  (a.2 = b.2 ∧ base a.1 b.1) ∨
  (a.1 = b.1 ∧ a.2.val = b.2.val + 1) ∨ extra a b

variable {base : B → B → Prop} {height : B → Nat}
    {extra : Vertex B d → Vertex B d → Prop}

theorem product_layered (hb : ∀ ⦃a b⦄, base a b → height a < height b)
    (hm : ∀ ⦃a b⦄, extra a b → a.2.val = 0 ∧ r ≤ b.2.val) :
    Layered (ProductArrow base extra) (fun a => a.2.val) (fun a => height a.1) r := by
  intro a b e
  rcases e with ⟨hl, e⟩ | ⟨_, hd⟩ | hj
  · exact .inl ⟨congrArg Fin.val hl, hb e⟩
  · exact .inr (.inl hd)
  · exact .inr (.inr (hm hj))

/-- Only the layer support of the extra arrows and a strictly increasing
rank on the base quiver are required. -/
theorem product_girth (hb : ∀ ⦃a b⦄, base a b → height a < height b)
    (hm : ∀ ⦃a b⦄, extra a b → a.2.val = 0 ∧ r ≤ b.2.val) :
    GirthAtLeast (ProductArrow base extra) (r + 1) :=
  layered_girth (product_layered hb hm)

end Product

end Han.Girth
