import Fomin971.Tower

/-!
# Kourovka 9.71 — the counterexample and the final theorem

`G = {x ↦ h x + c | h ∈ H, c ∈ K}` is a subgroup of `Equiv.Perm K`.  We prove:

* `G_twoTransitive`: `G` is 2-transitive on `K`;
* `G_stabilizer_locallySolvable`: every point stabiliser of `G` is locally soluble;
* `G_infinite`: `G` is infinite;
* `G_no_rep`, `G_no_rep_linear`: every finite-dimensional representation of `G` over any field
  is trivial;
* `answer : ¬ OriginalQuestion`: the answer to Kourovka 9.71 (Fomin) is negative.
-/

namespace Fomin971

noncomputable section

open Equiv

universe u v

/-! ### Translations and the group `G` -/

/-- The translation `x ↦ x + c`. -/
def trans (c : K) : Perm K := Equiv.addRight c

@[simp] theorem trans_apply (c x : K) : trans c x = x + c := rfl

theorem trans_inv_apply (c x : K) : (trans c)⁻¹ x = x - c := by
  rw [Perm.inv_eq_iff_eq, trans_apply, sub_add_cancel]

theorem H_map_add {h : Perm K} (hh : h ∈ H) (x y : K) : h (x + y) = h x + h y :=
  SL_map_add (H_le_SL hh) x y

theorem H_map_neg {h : Perm K} (hh : h ∈ H) (x : K) : h (-x) = -h x :=
  SL_map_neg (H_le_SL hh) x

theorem H_map_zero {h : Perm K} (hh : h ∈ H) : h 0 = 0 :=
  SL_map_zero (H_le_SL hh)

/-- The group `G = {x ↦ a * σ x + c}` of the paper: all `x ↦ h x + c` with `h ∈ H`, `c ∈ K`. -/
def G : Subgroup (Perm K) where
  carrier := {π | ∃ h ∈ H, ∃ c : K, ∀ x, π x = h x + c}
  mul_mem' := by
    rintro π π' ⟨h, hh, c, e⟩ ⟨h', hh', c', e'⟩
    refine ⟨h * h', mul_mem hh hh', h c' + c, fun x => ?_⟩
    rw [Perm.mul_apply, e, e', H_map_add hh, Perm.mul_apply, add_assoc]
  one_mem' := ⟨1, one_mem _, 0, fun x => by rw [add_zero]⟩
  inv_mem' := by
    rintro π ⟨h, hh, c, e⟩
    refine ⟨h⁻¹, inv_mem hh, -(h⁻¹ c), fun x => ?_⟩
    have hinv : ∀ y, h (h⁻¹ y) = y := fun y => h.apply_symm_apply y
    rw [Perm.inv_eq_iff_eq, e, H_map_add hh, H_map_neg hh, hinv, hinv, add_assoc,
      neg_add_cancel, add_zero]

theorem H_le_G : H ≤ G := fun h hh => ⟨h, hh, 0, fun x => by rw [add_zero]⟩

theorem trans_mem_G (c : K) : trans c ∈ G := ⟨1, one_mem _, c, fun _ => rfl⟩

/-! ### 2-transitivity, stabilisers, infinitude -/

/-- A permutation group `Γ` on `X` is 2-transitive: any ordered pair of distinct points can be
mapped to any other ordered pair of distinct points by an element of `Γ`. -/
def IsTwoTransitive {X : Type*} (Γ : Subgroup (Perm X)) : Prop :=
  ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g ∈ Γ, g a = c ∧ g b = d

/-- `G` is 2-transitive on `K` (it contains all `x ↦ α * x + β`, `α ≠ 0`). -/
theorem G_twoTransitive : IsTwoTransitive G := by
  intro a b c d hab hcd
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hα : (c - d) / (a - b) ≠ 0 := div_ne_zero (sub_ne_zero.2 hcd) hab'
  refine ⟨trans (c - (c - d) / (a - b) * a) * mulP (Units.mk0 _ hα),
    mul_mem (trans_mem_G _) (H_le_G (mulP_mem_H _)), ?_, ?_⟩
  · rw [Perm.mul_apply, mulP_apply, trans_apply, Units.val_mk0]
    ring
  · rw [Perm.mul_apply, mulP_apply, trans_apply, Units.val_mk0]
    field_simp
    ring

/-- Every point stabiliser of `G` is locally soluble: conjugating by the translation `x ↦ x + p`
embeds the stabiliser of `p` into `H`. -/
theorem G_stabilizer_locallySolvable (p : K) : LocallySolvable (MulAction.stabilizer G p) := by
  have hmem : ∀ g : MulAction.stabilizer G p, (trans p)⁻¹ * g.1.1 * trans p ∈ H := by
    intro g
    obtain ⟨h, hh, c, e⟩ := g.1.2
    have hfix : g.1.1 p = p := MulAction.mem_stabilizer_iff.1 g.2
    have key : (trans p)⁻¹ * g.1.1 * trans p = h := by
      ext y
      rw [Perm.mul_apply, Perm.mul_apply, trans_inv_apply, trans_apply, e, H_map_add hh,
        add_assoc, ← e, hfix, add_sub_cancel_right]
    rw [key]
    exact hh
  let f : MulAction.stabilizer G p →* H := MonoidHom.mk' (fun g => ⟨_, hmem g⟩)
    (fun a b => Subtype.ext (by
      change (trans p)⁻¹ * (a.1.1 * b.1.1) * trans p =
        (trans p)⁻¹ * a.1.1 * trans p * ((trans p)⁻¹ * b.1.1 * trans p)
      group))
  refine H_locallySolvable.of_injective f (fun a b hab => ?_)
  have h1 : (trans p)⁻¹ * a.1.1 * trans p = (trans p)⁻¹ * b.1.1 * trans p :=
    congrArg Subtype.val hab
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h1)))

/-- `G` is infinite (it contains all translations of the infinite field `K`). -/
theorem G_infinite : Infinite G :=
  Infinite.of_injective (fun c : K => (⟨trans c, trans_mem_G c⟩ : G)) (fun c d h => by
    have h0 : trans c 0 = trans d 0 := congrArg (fun g : G => g.1 0) h
    rwa [trans_apply, trans_apply, zero_add, zero_add] at h0)

/-! ### `G` has no non-trivial finite-dimensional representation -/

/-- Every homomorphism `G →* GL (Fin n) F`, `F` any field, is trivial. -/
theorem G_no_rep {F : Type*} [Field F] (n : ℕ) (ρ : G →* GL (Fin n) F) (g : G) : ρ g = 1 := by
  have hH : ∀ (h : Perm K) (hh : h ∈ H), ρ ⟨h, H_le_G hh⟩ = 1 := fun h hh =>
    H_no_rep n (ρ.comp (Subgroup.inclusion H_le_G)) ⟨h, hh⟩
  have hT : ∀ c : K, ρ ⟨trans c, trans_mem_G c⟩ = 1 := by
    intro c
    have e0 : trans c = trans (-c) * mulP (Units.mk0 (2 : K) two_ne_zero) * (trans (-c))⁻¹ *
        (mulP (Units.mk0 (2 : K) two_ne_zero))⁻¹ := by
      ext x
      rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ← map_inv, mulP_apply,
        trans_inv_apply, mulP_apply, trans_apply, trans_apply, mul_sub,
        Units.mul_inv_cancel_left, Units.val_mk0]
      ring
    have hm : ρ ⟨mulP (Units.mk0 (2 : K) two_ne_zero), H_le_G (mulP_mem_H _)⟩ = 1 :=
      hH _ (mulP_mem_H _)
    have e : (⟨trans c, trans_mem_G c⟩ : G) =
        ⟨trans (-c), trans_mem_G _⟩ *
          ⟨mulP (Units.mk0 (2 : K) two_ne_zero), H_le_G (mulP_mem_H _)⟩ *
          (⟨trans (-c), trans_mem_G _⟩ : G)⁻¹ *
          (⟨mulP (Units.mk0 (2 : K) two_ne_zero), H_le_G (mulP_mem_H _)⟩ : G)⁻¹ :=
      Subtype.ext e0
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hm, mul_one, mul_inv_cancel, inv_one,
      mul_one]
  obtain ⟨h, hh, c, e⟩ := g.2
  have hg : g = ⟨trans c, trans_mem_G c⟩ * ⟨h, H_le_G hh⟩ :=
    Subtype.ext (Equiv.ext fun x => by
      rw [e, Subgroup.coe_mul, Perm.mul_apply, trans_apply])
  rw [hg, map_mul, hT, hH h hh, one_mul]

/-- Every representation of `G` on a finite-dimensional vector space over any field is
trivial. -/
theorem G_no_rep_linear (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : G →* (V →ₗ[F] V)) (g : G) : ρ g = 1 := by
  let φ : (V →ₗ[F] V) ≃ₐ[F] Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F :=
    LinearMap.toMatrixAlgEquiv (Module.finBasis F V)
  let ρ' : G →* GL (Fin (Module.finrank F V)) F :=
    ((MonoidHomClass.toMonoidHom φ).comp ρ).toHomUnits
  have h : ρ' g = 1 := G_no_rep _ ρ' g
  have h2 : φ (ρ g) = 1 := congrArg Units.val h
  exact φ.injective (h2.trans (map_one φ).symm)

/-! ### The original question and its negation -/

/-- **Kourovka Notebook 9.71 (A. N. Fomin).**  "Is it true that every infinite 2-transitive
permutation group with locally soluble point stabiliser has a non-trivial irreducible
finite-dimensional representation over some field?"

A representation of `Γ` on the `F`-vector space `V` is a monoid homomorphism
`ρ : Γ →* (V →ₗ[F] V)`.  It is *irreducible* if `V ≠ 0` and the only `ρ`-invariant subspaces are
`⊥` and `⊤`; it is *non-trivial* if `ρ g ≠ 1` for some `g`. -/
def OriginalQuestion : Prop :=
  ∀ (X : Type) (Γ : Subgroup (Perm X)),
    Infinite Γ → IsTwoTransitive Γ →
    (∀ x : X, LocallySolvable (MulAction.stabilizer Γ x)) →
    ∃ (F : Type u) (_ : Field F) (V : Type v) (_ : AddCommGroup V) (_ : Module F V)
      (_ : FiniteDimensional F V) (ρ : Γ →* (V →ₗ[F] V)),
      (Nontrivial V ∧
        ∀ W : Submodule F V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ g, ρ g ≠ 1

/-- The answer to Kourovka 9.71 is negative. -/
theorem answer : ¬ OriginalQuestion.{u, v} := by
  intro hQ
  obtain ⟨F, _, V, _, _, _, ρ, -, g, hg⟩ :=
    hQ K G G_infinite G_twoTransitive G_stabilizer_locallySolvable
  exact hg (G_no_rep_linear F V ρ g)

/-- The same question with representations given by matrices: `ρ : Γ →* GL (Fin n) F`, acting on
column vectors `Fin n → F` by `Matrix.mulVec`. -/
def OriginalQuestionMatrix : Prop :=
  ∀ (X : Type) (Γ : Subgroup (Perm X)),
    Infinite Γ → IsTwoTransitive Γ →
    (∀ x : X, LocallySolvable (MulAction.stabilizer Γ x)) →
    ∃ (F : Type u) (_ : Field F) (n : ℕ) (ρ : Γ →* GL (Fin n) F),
      (0 < n ∧
        ∀ W : Submodule F (Fin n → F),
          (∀ g, ∀ w ∈ W, (ρ g : Matrix (Fin n) (Fin n) F).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ g, ρ g ≠ 1

/-- The matrix form of the question also has a negative answer. -/
theorem answer_matrix : ¬ OriginalQuestionMatrix.{u} := by
  intro hQ
  obtain ⟨F, _, n, ρ, -, g, hg⟩ :=
    hQ K G G_infinite G_twoTransitive G_stabilizer_locallySolvable
  exact hg (G_no_rep n ρ g)

end

end Fomin971
