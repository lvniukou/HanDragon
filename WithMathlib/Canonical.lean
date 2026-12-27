import WithMathlib.UnitSplit

/-! The adjunction unit is determined by a single canonical comparison.
The map below is the adjunct of the actual quotient projection, once the
restricted quotient has been identified. -/
open CategoryTheory
noncomputable section

namespace Han.Canonical
universe u v u' v'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X Y : C} {S : D} (f : X ⟶ Y) (u : Y ≅ R.obj S)

def comparison : L.obj X ⟶ S := (adj.homEquiv X S).symm (f ≫ u.hom)

theorem factors :
    adj.homEquiv X S (comparison adj f u) = f ≫ u.hom :=
  (adj.homEquiv X S).apply_symm_apply _

variable [IsIso (comparison adj f u)]

def unitIso : Y ≅ R.obj (L.obj X) :=
  u ≪≫ R.mapIso (asIso (comparison adj f u)).symm

theorem unit_eq : f ≫ (unitIso adj f u).hom = adj.unit.app X := by
  change f ≫ u.hom ≫ R.map (inv (comparison adj f u)) = _
  rw [← Category.assoc, ← factors adj f u, ← adj.homEquiv_naturality_right,
      IsIso.hom_inv_id, adj.homEquiv_id]

end Han.Canonical
