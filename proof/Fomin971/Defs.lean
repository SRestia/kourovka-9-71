import Mathlib

/-!
# Kourovka 9.71 — shared definitions
-/

namespace Fomin971

/-- A group is locally soluble if every finitely generated subgroup is soluble. -/
def LocallySolvable (G : Type*) [Group G] : Prop :=
  ∀ s : Finset G, Group.IsSolvable (Subgroup.closure (s : Set G))

end Fomin971
