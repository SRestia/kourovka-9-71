import Fomin971.Defs

/-!
# Kourovka 9.71 — general lemmas on locally soluble groups

* `LocallySolvable.of_ker_comm`: if `f : G →* G'` has commutative kernel and `G'` is locally
  soluble, then `G` is locally soluble.
* `LocallySolvable.of_injective`, `LocallySolvable.subgroup_mono`: local solubility passes to
  groups that embed, in particular to smaller subgroups.
* `locallySolvable_of_forall_exists`: a subgroup in which every finite subset lies in a soluble
  subgroup of the ambient group is locally soluble.
* `le_normalizer_of`: a one-sided conjugation condition suffices for `H ≤ normalizer N`.
-/

namespace Fomin971

variable {G G' : Type*} [Group G] [Group G']

/-- An extension of a locally soluble group by a commutative kernel is locally soluble. -/
theorem LocallySolvable.of_ker_comm (f : G →* G')
    (hker : ∀ a ∈ f.ker, ∀ b ∈ f.ker, a * b = b * a) (h : LocallySolvable G') :
    LocallySolvable G := by
  classical
  intro s
  have hQ : Group.IsSolvable (Subgroup.closure ((s.image f : Finset G') : Set G')) :=
    h (s.image f)
  have hmem : ∀ x : Subgroup.closure (s : Set G),
      (f.comp (Subgroup.closure (s : Set G)).subtype) x ∈
        Subgroup.closure ((s.image f : Finset G') : Set G') := by
    intro x
    have hx : f x ∈ (Subgroup.closure (s : Set G)).map f := Subgroup.mem_map_of_mem f x.2
    rw [MonoidHom.map_closure] at hx
    rw [Finset.coe_image]
    exact hx
  let g : Subgroup.closure (s : Set G) →* Subgroup.closure ((s.image f : Finset G') : Set G') :=
    (f.comp (Subgroup.closure (s : Set G)).subtype).codRestrict _ hmem
  have : Group.IsSolvable g.ker := Group.isSolvable_of_comm (fun a b => by
    have ha : f a.1.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 a.2)
    have hb : f b.1.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 b.2)
    exact Subtype.ext (Subtype.ext
      (hker _ (MonoidHom.mem_ker.2 ha) _ (MonoidHom.mem_ker.2 hb))))
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g (Subgroup.range_subtype _).ge

/-- A group that embeds in a locally soluble group is locally soluble. -/
theorem LocallySolvable.of_injective (f : G →* G') (hf : Function.Injective f)
    (h : LocallySolvable G') : LocallySolvable G :=
  h.of_ker_comm f (fun a ha b hb => by
    rw [hf (((MonoidHom.mem_ker).1 ha).trans (map_one f).symm),
      hf (((MonoidHom.mem_ker).1 hb).trans (map_one f).symm)])

/-- A subgroup of a locally soluble subgroup is locally soluble. -/
theorem LocallySolvable.subgroup_mono {H H' : Subgroup G} (hle : H ≤ H')
    (h : LocallySolvable H') : LocallySolvable H :=
  h.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- If every finite subset of the subgroup `H` lies in a soluble subgroup of the ambient group,
then `H` is locally soluble. -/
theorem locallySolvable_of_forall_exists (H : Subgroup G)
    (h : ∀ s : Finset G, (s : Set G) ⊆ H →
      ∃ B : Subgroup G, Group.IsSolvable B ∧ (s : Set G) ⊆ B) :
    LocallySolvable H := by
  classical
  intro s
  obtain ⟨B, hB, hsB⟩ := h (s.image H.subtype) (by
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2)
  have hle : Subgroup.closure (s : Set H) ≤ B.comap H.subtype := by
    rw [Subgroup.closure_le]
    intro x hx
    refine hsB ?_
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  let f : Subgroup.closure (s : Set H) →* B :=
    (H.subtype.comp (Subgroup.closure (s : Set H)).subtype).codRestrict B (fun x => hle x.2)
  have hf : Function.Injective f := fun a b hab => by
    have h1 : (f a).1 = (f b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h1)
  exact Group.isSolvable_of_isSolvable_injective hf

/-- To show `H ≤ normalizer N` it suffices to check `g * n * g⁻¹ ∈ N` for `g ∈ H`, `n ∈ N`. -/
theorem le_normalizer_of {H N : Subgroup G}
    (h : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N) : H ≤ Subgroup.normalizer (N : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro n
  refine ⟨h g hg n, fun hn => ?_⟩
  have h' := h g⁻¹ (inv_mem hg) _ hn
  simpa [mul_assoc] using h'

end Fomin971
