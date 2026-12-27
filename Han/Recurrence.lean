import Std

/-!
# The homological argument for a split square-zero extension

The input objects are **isomorphism classes** of connective complexes of
S-bimodules. Hence tensor identities on objects can be stated as equalities.
For each graded homology group we retain its underlying pointed type. We use
actual pointed isomorphisms, products and image/kernel exactness below.

`Setup` lists the external homological inputs. In particular it asks for a
single splitting of Y, not a splitting of each tensor power or degree.
`Powers` is the separate input furnished by the projector argument.
The proof computes a finite product in each degree, with no infinite
coproducts, convergence hypothesis or uniform bound on the powers.
-/

namespace Han.Recurrence

universe u

structure Pointed where
  Carrier : Type u
  zero : Carrier

def IsZero (A : Pointed) : Prop := ∀ x : A.Carrier, x = A.zero

def Nonzero (A : Pointed) : Prop := ∃ x : A.Carrier, x ≠ A.zero

theorem Nonzero.not_zero {A : Pointed} (h : Nonzero A) : ¬ IsZero A := by
  obtain ⟨x, hx⟩ := h
  exact fun hz => hx (hz x)

def zeroObject : Pointed.{u} := ⟨PUnit, PUnit.unit⟩

theorem zeroObject_isZero : IsZero zeroObject.{u} := by
  intro x
  cases x
  rfl

def pair (A B : Pointed) : Pointed :=
  ⟨A.Carrier × B.Carrier, (A.zero, B.zero)⟩

theorem pair_isZero_iff {A B : Pointed} :
    IsZero (pair A B) ↔ IsZero A ∧ IsZero B := by
  constructor
  · intro h
    exact ⟨fun x => congrArg Prod.fst (h (x, B.zero)),
      fun y => congrArg Prod.snd (h (A.zero, y))⟩
  · rintro ⟨ha, hb⟩ ⟨x, y⟩
    exact Prod.ext (ha x) (hb y)

theorem Nonzero.left {A : Pointed} (h : Nonzero A) (B : Pointed) :
    Nonzero (pair A B) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨(x, B.zero), fun e => hx (congrArg Prod.fst e)⟩

theorem Nonzero.right {B : Pointed} (h : Nonzero B) (A : Pointed) :
    Nonzero (pair A B) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨(A.zero, y), fun e => hy (congrArg Prod.snd e)⟩

/-- A bijection preserving the distinguished element. -/
structure Iso (A B : Pointed) where
  f : A.Carrier → B.Carrier
  g : B.Carrier → A.Carrier
  gf : ∀ x, g (f x) = x
  fg : ∀ y, f (g y) = y
  map_zero : f A.zero = B.zero

namespace Iso

variable {A B C D : Pointed}

def refl (A : Pointed) : Iso A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, rfl⟩

def trans (e : Iso A B) (i : Iso B C) : Iso A C where
  f x := i.f (e.f x)
  g z := e.g (i.g z)
  gf x := by rw [i.gf, e.gf]
  fg z := by rw [e.fg, i.fg]
  map_zero := by rw [e.map_zero, i.map_zero]

def prod (e : Iso A B) (i : Iso C D) : Iso (pair A C) (pair B D) where
  f p := (e.f p.1, i.f p.2)
  g p := (e.g p.1, i.g p.2)
  gf p := Prod.ext (e.gf p.1) (i.gf p.2)
  fg p := Prod.ext (e.fg p.1) (i.fg p.2)
  map_zero := Prod.ext e.map_zero i.map_zero

theorem zero_iff (e : Iso A B) : IsZero A ↔ IsZero B := by
  constructor
  · intro h y
    calc
      y = e.f (e.g y) := (e.fg y).symm
      _ = e.f A.zero := congrArg e.f (h _)
      _ = B.zero := e.map_zero
  · intro h x
    calc
      x = e.g (e.f x) := (e.gf x).symm
      _ = e.g B.zero := congrArg e.g (h _)
      _ = e.g (e.f A.zero) := congrArg e.g e.map_zero.symm
      _ = A.zero := e.gf _

theorem pull_nonzero (e : Iso A B) (h : Nonzero B) : Nonzero A := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.g y, fun hzero => hy ?_⟩
  exact (e.fg y).symm.trans ((congrArg e.f hzero).trans e.map_zero)

end Iso

/-- The fragment L → M → R of the long exact sequence, exact at M. -/
structure Exact (L M R : Pointed) where
  f : L.Carrier → M.Carrier
  g : M.Carrier → R.Carrier
  f_zero : f L.zero = M.zero
  g_zero : g M.zero = R.zero
  ker_eq_image : ∀ y, g y = R.zero ↔ ∃ x, f x = y

theorem Exact.middle_zero {L M R : Pointed} (e : Exact L M R)
    (hl : IsZero L) (hr : IsZero R) : IsZero M := by
  intro y
  obtain ⟨x, hx⟩ := (e.ker_eq_image y).mp (hr (e.g y))
  exact hx.symm.trans ((congrArg e.f (hl x)).trans e.f_zero)

abbrev Graded := Nat → Pointed

def Unbounded (G : Graded) : Prop :=
  ∀ b : Nat, ∃ d : Nat, b < d ∧ Nonzero (G d)

def VanishesAboveZero (G : Graded) : Prop :=
  ∀ d : Nat, 0 < d → IsZero (G d)

/-- The homological shift [1] of a connective object has zero H₀. -/
def shifted (G : Graded) : Graded
  | 0 => zeroObject
  | d + 1 => G d

/-- Only the laws on isomorphism classes used in the calculation. -/
structure Tensor where
  Obj : Type u
  one : Obj
  mul : Obj → Obj → Obj
  sum : Obj → Obj → Obj
  shift : Obj → Obj
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  sum_mul : ∀ x y z, mul (sum x y) z = sum (mul x z) (mul y z)
  shift_mul : ∀ x y, mul (shift x) y = shift (mul x y)

namespace Tensor

def pow (C : Tensor) (m : C.Obj) : Nat → C.Obj
  | 0 => C.one
  | n + 1 => C.mul m (pow C m n)

theorem pow_zero (C : Tensor) (m : C.Obj) : C.pow m 0 = C.one := rfl

theorem pow_succ (C : Tensor) (m : C.Obj) (n : Nat) :
    C.pow m (n + 1) = C.mul m (C.pow m n) := rfl

theorem pow_one (C : Tensor) (m : C.Obj) : C.pow m 1 = m := C.mul_one m

/-- Tⱼ = Y ⊗ Xⱼ, where Xⱼ is the j-th derived tensor power of m. -/
def tower (C : Tensor) (Y m : C.Obj) (j : Nat) := C.mul Y (C.pow m j)

theorem tower_zero (C : Tensor) (Y m : C.Obj) : C.tower Y m 0 = Y := C.mul_one Y

end Tensor

/-- Ordinary homology and homology of the derived trace both obey these laws. -/
structure Homology (C : Tensor.{u}) where
  H : C.Obj → Graded.{u}
  sumIso : ∀ x y d, Iso (H (C.sum x y) d) (pair (H x d) (H y d))
  shiftIso : ∀ x d, Iso (H (C.shift x) d) (shifted (H x) d)

/-- External input about positive tensor powers. The detecting degree may
depend on n. In particular we do not require ordinary tensor powers to survive. -/
structure Powers (C : Tensor) (h tr : Homology C) (m : C.Obj) : Prop where
  detected : ∀ n : Nat, 0 < n → ∃ d : Nat, Nonzero (h.H (C.pow m n) d)
  traceless : ∀ n : Nat, 0 < n → ∀ d : Nat, IsZero (tr.H (C.pow m n) d)

/-- The intended interpretation is m = M, Y = S ⊗ᴸ_A S. The hypotheses
after the four graded families express the split triangle, directedness of S,
trace cyclicity, the Tor identification, change of coefficients, and the
long exact sequence for 0 → M → A → S → 0. -/
structure Setup where
  C : Tensor
  h : Homology C
  tr : Homology C
  m : C.Obj
  Y : C.Obj
  tor : Graded
  hh : Graded
  coeff : C.Obj → Graded
  split : Y = C.sum C.one (C.shift (C.mul Y m))
  directed : VanishesAboveZero (tr.H C.one)
  cyclic : ∀ x y d, Iso (tr.H (C.mul x y) d) (tr.H (C.mul y x) d)
  torIso : ∀ d, Iso (tor d) (h.H Y d)
  change : ∀ x d, Iso (coeff x d) (tr.H (C.mul x Y) d)
  coefficientExact : ∀ d, Exact (coeff m d) (hh d) (coeff C.one d)

structure Data extends Setup where
  powers : Powers C h tr m

/-- In degree d the only possible terms have indices (n+k, d-k) for
0 ≤ k ≤ d. The terminating factor is the zero object. -/
def diagonal (G : Nat → Graded) : Nat → Nat → Pointed
  | n, 0 => pair (G n 0) zeroObject
  | n, d + 1 => pair (G n (d + 1)) (diagonal G (n + 1) d)

theorem diagonal_zero_iff (G : Nat → Graded) (n d : Nat) :
    IsZero (diagonal G n d) ↔
      ∀ k j : Nat, k + j = d → IsZero (G (n + k) j) := by
  induction d generalizing n with
  | zero =>
    rw [diagonal, pair_isZero_iff]
    constructor
    · intro h k j e
      have hk : k = 0 := by omega
      have hj : j = 0 := by omega
      subst k
      subst j
      exact h.1
    · intro h
      exact ⟨h 0 0 rfl, zeroObject_isZero⟩
  | succ d ih =>
    rw [diagonal, pair_isZero_iff, ih]
    constructor
    · intro h k j e
      cases k with
      | zero =>
        have hj : j = d + 1 := by omega
        subst j
        exact h.1
      | succ k =>
        rw [show n + k.succ = n + 1 + k by omega]
        exact h.2 k j (by omega)
    · intro h
      refine ⟨h 0 (d + 1) (by omega), ?_⟩
      intro k j e
      rw [show n + 1 + k = n + k.succ by omega]
      exact h k.succ j (by omega)

/-- A nonzero class embeds by putting zero in the other factors. -/
theorem diagonal_nonzero (G : Nat → Graded) (n k j : Nat)
    (h : Nonzero (G (n + k) j)) : Nonzero (diagonal G n (k + j)) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add]
    cases j with
    | zero => exact h.left _
    | succ j => exact h.left _
  | succ k ih =>
    rw [Nat.succ_add, diagonal]
    apply Nonzero.right
    apply ih
    rw [show n + 1 + k = n + k.succ by omega]
    exact h

namespace Setup

variable (s : Setup)

def term (F : Homology s.C) (n : Nat) := F.H (s.C.pow s.m n)

def row (F : Homology s.C) (n : Nat) := F.H (s.C.tower s.Y s.m n)

/-- Tensor the one given splitting on the right with Xₙ. -/
theorem splitAt (n : Nat) :
    s.C.tower s.Y s.m n =
      s.C.sum (s.C.pow s.m n) (s.C.shift (s.C.tower s.Y s.m (n + 1))) := by
  calc
    s.C.tower s.Y s.m n =
        s.C.mul (s.C.sum s.C.one (s.C.shift (s.C.mul s.Y s.m))) (s.C.pow s.m n) :=
      congrArg (fun y => s.C.mul y (s.C.pow s.m n)) s.split
    _ = _ := by rw [s.C.sum_mul, s.C.one_mul, s.C.shift_mul, s.C.assoc]; rfl

def splitDegree (F : Homology s.C) (n d : Nat) :
    Iso (s.row F n d)
      (pair (s.term F n d) (shifted (s.row F (n + 1)) d)) := by
  unfold row term
  rw [s.splitAt n]
  exact (F.sumIso _ _ _).trans ((Iso.refl _).prod (F.shiftIso _ _))

/-- Iterate the splitting exactly d+1 times to compute degree d. -/
def decompose (F : Homology s.C) (n d : Nat) :
    Iso (s.row F n d) (diagonal (s.term F) n d) := by
  induction d generalizing n with
  | zero => exact s.splitDegree F n 0
  | succ d ih =>
    exact (s.splitDegree F n (d + 1)).trans ((Iso.refl _).prod (ih (n + 1)))

theorem rowZeroIff (F : Homology s.C) (n d : Nat) :
    IsZero (s.row F n d) ↔
      ∀ k j : Nat, k + j = d → IsZero (s.term F (n + k) j) :=
  (s.decompose F n d).zero_iff.trans (diagonal_zero_iff _ _ _)

def torToRow (d : Nat) : Iso (s.tor d) (s.row s.h 0 d) := by
  unfold row
  rw [Tensor.tower_zero]
  exact s.torIso d

theorem torNonzero (k j : Nat) (h : Nonzero (s.h.H (s.C.pow s.m k) j)) :
    Nonzero (s.tor (k + j)) := by
  apply (s.torToRow (k + j)).pull_nonzero
  apply (s.decompose s.h 0 (k + j)).pull_nonzero
  apply diagonal_nonzero
  rw [Nat.zero_add]
  exact h

theorem torUnbounded (hp : Powers s.C s.h s.tr s.m) : Unbounded s.tor := by
  intro b
  obtain ⟨j, hj⟩ := hp.detected (b + 1) (Nat.succ_pos b)
  exact ⟨b + 1 + j, by omega, s.torNonzero (b + 1) j hj⟩

/-- The only possible surviving trace term is n=k=j=0. -/
theorem traceRowZero (hp : Powers s.C s.h s.tr s.m) (n d : Nat)
    (hnd : 0 < n + d) : IsZero (s.row s.tr n d) := by
  apply (s.rowZeroIff s.tr n d).mpr
  intro k j e
  by_cases hk : n + k = 0
  · rw [hk]
    exact s.directed j (by omega)
  · exact hp.traceless (n + k) (by omega) j

/-- Move Y past the coefficient by cyclicity before using the recurrence. -/
def coeffToRow (n d : Nat) :
    Iso (s.coeff (s.C.pow s.m n) d) (s.row s.tr n d) :=
  (s.change _ _).trans (s.cyclic _ _ _)

theorem coeffPowerZero (hp : Powers s.C s.h s.tr s.m) (n d : Nat)
    (hnd : 0 < n + d) : IsZero (s.coeff (s.C.pow s.m n) d) :=
  (s.coeffToRow n d).zero_iff.mpr (s.traceRowZero hp n d hnd)

theorem coeffMZero (hp : Powers s.C s.h s.tr s.m) (d : Nat) :
    IsZero (s.coeff s.m d) := by
  have h := s.coeffPowerZero hp 1 d (by omega)
  rw [Tensor.pow_one] at h
  exact h

theorem coeffSPositive (hp : Powers s.C s.h s.tr s.m) :
    VanishesAboveZero (s.coeff s.C.one) := by
  intro d hd
  exact s.coeffPowerZero hp 0 d (by omega)

theorem hhPositive (hp : Powers s.C s.h s.tr s.m) : VanishesAboveZero s.hh := by
  intro d hd
  exact (s.coefficientExact d).middle_zero (s.coeffMZero hp d) (s.coeffSPositive hp d hd)

end Setup

theorem recurrenceOfPowers (s : Setup) (hp : Powers s.C s.h s.tr s.m) :
    Unbounded s.tor ∧ VanishesAboveZero s.hh :=
  ⟨s.torUnbounded hp, s.hhPositive hp⟩

theorem recurrence (D : Data) : Unbounded D.tor ∧ VanishesAboveZero D.hh :=
  recurrenceOfPowers D.toSetup D.powers

theorem noFiniteBound (D : Data) :
    ¬ (∃ b : Nat, ∀ d : Nat, b < d → IsZero (D.tor d)) := by
  rintro ⟨b, hb⟩
  obtain ⟨d, hd, hn⟩ := (recurrence D).1 b
  exact hn.not_zero (hb d hd)

end Han.Recurrence
