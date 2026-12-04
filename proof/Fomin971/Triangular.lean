import Fomin971.Model
import Fomin971.LocSolv

/-!
# Kourovka 9.71 — the scaling automorphisms and the triangular group

Using only the three interface facts about the field `K` (`t_ne_zero`, `closure_range_t`,
`exists_scale`) we define the automorphisms `sig j b` (`t j ↦ b * t j`, other variables fixed),
prove the relations (R3)(a) and (R4) of the paper, and show that the group `Tbig` of
"triangular automorphisms of finite support" is locally soluble (Lemma 4.1).

The organisation of Lemma 4.1 is as follows.

* `IsTri τ`: `τ` maps every `below s` into itself and `τ (t i) ∈ below i * t i` for every `i`.
* `Tri`: the subgroup of `τ` with `IsTri τ` and `IsTri τ⁻¹`.
* `B S` (`S` a finite set of indices): the `τ ∈ Tri` fixing `t i` for all `i ∉ S`.
* `B ∅ = ⊥`, and if `a` is smaller than every element of `S` then every commutator of elements of
  `B (insert a S)` fixes `t a`, hence lies in `B S`.  So `B S` is soluble by induction on `S`.
* `Tbig = ⋃ S, B S` is therefore locally soluble, and it contains every `sig j b`.
-/

namespace Fomin971

open scoped commutatorElement

noncomputable section

/-! ### Generalities on `K` -/

/-- Two ring endomorphisms of `K` agreeing on all variables are equal. -/
theorem ringHom_ext_t {f g : K →+* K} (h : ∀ i, f (t i) = g (t i)) : f = g :=
  RingHom.eq_of_eqOn_of_field_closure_eq_top closure_range_t (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Two automorphisms of `K` agreeing on all variables are equal. -/
theorem ringAut_ext_t {σ τ : RingAut K} (h : ∀ i, σ (t i) = τ (t i)) : σ = τ :=
  RingEquiv.ext fun x =>
    DFunLike.congr_fun (ringHom_ext_t (f := (σ : K →+* K)) (g := (τ : K →+* K)) h) x

theorem below_mono {l j : ℚ} (h : l ≤ j) : below l ≤ below j :=
  Subfield.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem t_mem_below {i j : ℚ} (h : i < j) : t i ∈ below j :=
  Subfield.subset_closure ⟨i, h, rfl⟩

/-- An automorphism fixing all `t i` with `i < j` fixes `below j` pointwise. -/
theorem fix_below {τ : RingAut K} {j : ℚ} (h : ∀ i, i < j → τ (t i) = t i) {x : K}
    (hx : x ∈ below j) : τ x = x := by
  have key : Set.EqOn (τ : K →+* K) (RingHom.id K) (Subfield.closure (t '' Set.Iio j)) :=
    RingHom.eqOn_field_closure (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
  exact key hx

/-- Every element of `below j` already lies in `below l` for some `l < j`. -/
theorem exists_lt_mem_below {j : ℚ} {b : K} (hb : b ∈ below j) : ∃ l, l < j ∧ b ∈ below l := by
  have hdir : Directed (· ≤ ·) (fun l : Set.Iio j => below l) :=
    Monotone.directed_le (fun _ _ h => below_mono h)
  have hle : below j ≤ ⨆ l : Set.Iio j, below l := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨l, hil, hlj⟩ := exists_between (Set.mem_Iio.1 hi)
    exact (le_iSup (fun l : Set.Iio j => below l) ⟨l, hlj⟩) (t_mem_below hil)
  obtain ⟨l₀, hl₀⟩ := exists_lt j
  have : Nonempty (Set.Iio j) := ⟨⟨l₀, hl₀⟩⟩
  obtain ⟨⟨l, hl⟩, h⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hb)
  exact ⟨l, hl, h⟩

/-- Every element of `K` lies in some `below j`. -/
theorem exists_mem_below (b : K) : ∃ j, b ∈ below j := by
  have hdir : Directed (· ≤ ·) below := Monotone.directed_le (fun _ _ h => below_mono h)
  have hle : (⊤ : Subfield K) ≤ ⨆ l : ℚ, below l := by
    rw [← closure_range_t]
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (le_iSup below (i + 1)) (t_mem_below (lt_add_one i))
  exact (Subfield.mem_iSup_of_directed hdir).1 (hle (Subfield.mem_top b))

/-! ### The automorphisms `sig j b` -/

open Classical in
/-- The automorphism `σ_{j,b}`: `t j ↦ b * t j`, all other variables fixed
(`b ∈ below j`, `b ≠ 0`; for other `b` the value is the junk value `1`). -/
def sig (j : ℚ) (b : K) : RingAut K :=
  if h : b ∈ below j ∧ b ≠ 0 then Classical.choose (exists_scale j b h.1 h.2) else 1

theorem sig_t_self {j : ℚ} {b : K} (hb : b ∈ below j) (hb0 : b ≠ 0) :
    sig j b (t j) = b * t j := by
  rw [sig, dif_pos ⟨hb, hb0⟩]
  exact (Classical.choose_spec (exists_scale j b hb hb0)).1

theorem sig_t_of_ne {j i : ℚ} (b : K) (h : i ≠ j) : sig j b (t i) = t i := by
  unfold sig
  split_ifs with hb
  · exact (Classical.choose_spec (exists_scale j b hb.1 hb.2)).2 i h
  · rfl

/-- `sig j b` fixes `below j` pointwise. -/
theorem sig_fix {j : ℚ} (b : K) {x : K} (hx : x ∈ below j) : sig j b x = x :=
  fix_below (fun _ hi => sig_t_of_ne b hi.ne) hx

theorem sig_mul {j : ℚ} {b c : K} (hb : b ∈ below j) (hb0 : b ≠ 0) (hc : c ∈ below j)
    (hc0 : c ≠ 0) : sig j b * sig j c = sig j (b * c) := by
  refine ringAut_ext_t fun i => ?_
  rw [RingAut.mul_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [sig_t_self hc hc0, map_mul, sig_fix b hc, sig_t_self hb hb0,
      sig_t_self (mul_mem hb hc) (mul_ne_zero hb0 hc0)]
    ring
  · rw [sig_t_of_ne c hij, sig_t_of_ne b hij, sig_t_of_ne (b * c) hij]

theorem sig_one (j : ℚ) : sig j 1 = 1 := by
  refine ringAut_ext_t fun i => ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [sig_t_self (one_mem _) one_ne_zero, one_mul, RingAut.one_apply]
  · rw [sig_t_of_ne 1 hij, RingAut.one_apply]

theorem sig_inv {j : ℚ} {b : K} (hb : b ∈ below j) (hb0 : b ≠ 0) :
    (sig j b)⁻¹ = sig j b⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [sig_mul hb hb0 (inv_mem hb) (inv_ne_zero hb0), mul_inv_cancel₀ hb0, sig_one]

/-- `sig j b` maps every `below s` into itself. -/
theorem sig_mem_below {j : ℚ} {b : K} (hb : b ∈ below j) (hb0 : b ≠ 0) (s : ℚ) {x : K}
    (hx : x ∈ below s) : sig j b x ∈ below s := by
  have hle : below s ≤ (below s).comap (sig j b : K →+* K) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    change sig j b (t i) ∈ below s
    rcases eq_or_ne i j with rfl | hij
    · rw [sig_t_self hb hb0]
      exact mul_mem (below_mono (le_of_lt hi) hb) (t_mem_below hi)
    · rw [sig_t_of_ne b hij]
      exact t_mem_below hi
  exact hle hx

/-- Relation (R3)(a): for `l < j`, conjugating `σ_{j,b}` by `σ_{l,c}` gives `σ_{j,σ_{l,c}(b)}`. -/
theorem sig_conj {l j : ℚ} (hlj : l < j) {c b : K} (hc : c ∈ below l) (hc0 : c ≠ 0)
    (hb : b ∈ below j) (hb0 : b ≠ 0) :
    sig l c * sig j b = sig j (sig l c b) * sig l c := by
  have hb' : sig l c b ∈ below j := sig_mem_below hc hc0 j hb
  have hb0' : sig l c b ≠ 0 := (map_ne_zero (sig l c)).2 hb0
  refine ringAut_ext_t fun i => ?_
  rw [RingAut.mul_apply, RingAut.mul_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [sig_t_self hb hb0, map_mul, sig_t_of_ne c hlj.ne', sig_t_self hb' hb0']
  · rw [sig_t_of_ne b hij]
    rcases eq_or_ne i l with rfl | hil
    · rw [sig_fix _ (sig_mem_below hc hc0 j (t_mem_below hlj))]
    · rw [sig_t_of_ne c hil, sig_t_of_ne _ hij]

/-- Relation (R4): for `l < j` and `b ∈ below l`, `σ_{j,b}` is the commutator of `σ_{l,b}` and
`σ_{j,t_l}`. -/
theorem sig_eq_commutator {l j : ℚ} (hlj : l < j) {b : K} (hb : b ∈ below l) (hb0 : b ≠ 0) :
    sig j b = sig l b * sig j (t l) * (sig l b)⁻¹ * (sig j (t l))⁻¹ := by
  have htl : t l ∈ below j := t_mem_below hlj
  have hbj : b ∈ below j := below_mono hlj.le hb
  rw [sig_conj hlj hb hb0 htl (t_ne_zero l), mul_inv_cancel_right, sig_t_self hb hb0,
    sig_inv htl (t_ne_zero l),
    sig_mul (mul_mem hbj htl) (mul_ne_zero hb0 (t_ne_zero l)) (inv_mem htl)
      (inv_ne_zero (t_ne_zero l)),
    mul_inv_cancel_right₀ (t_ne_zero l)]

/-! ### Triangular automorphisms -/

/-- `τ` is (upper) triangular: it maps each `below s` into itself and multiplies each variable
`t i` by an element of `below i`. -/
def IsTri (τ : RingAut K) : Prop :=
  (∀ s x, x ∈ below s → τ x ∈ below s) ∧ ∀ i, ∃ c ∈ below i, τ (t i) = c * t i

theorem IsTri.mul {σ τ : RingAut K} (hσ : IsTri σ) (hτ : IsTri τ) : IsTri (σ * τ) := by
  refine ⟨fun s x hx => hσ.1 s _ (hτ.1 s x hx), fun i => ?_⟩
  obtain ⟨c, hc, h⟩ := hτ.2 i
  obtain ⟨d, hd, h'⟩ := hσ.2 i
  exact ⟨σ c * d, mul_mem (hσ.1 i c hc) hd, by rw [RingAut.mul_apply, h, map_mul, h', mul_assoc]⟩

theorem isTri_one : IsTri 1 :=
  ⟨fun _ _ h => h, fun i => ⟨1, one_mem _, by rw [RingAut.one_apply, one_mul]⟩⟩

theorem isTri_sig {j : ℚ} {b : K} (hb : b ∈ below j) (hb0 : b ≠ 0) : IsTri (sig j b) := by
  refine ⟨fun s x hx => sig_mem_below hb hb0 s hx, fun i => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨b, hb, sig_t_self hb hb0⟩
  · exact ⟨1, one_mem _, by rw [sig_t_of_ne b hij, one_mul]⟩

/-- The group of triangular automorphisms (triangular together with their inverses). -/
def Tri : Subgroup (RingAut K) where
  carrier := {τ | IsTri τ ∧ IsTri τ⁻¹}
  mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, by rw [mul_inv_rev]; exact hb.2.mul ha.2⟩
  one_mem' := ⟨isTri_one, by rw [inv_one]; exact isTri_one⟩
  inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem sig_mem_Tri {j : ℚ} {b : K} (hb : b ∈ below j) (hb0 : b ≠ 0) : sig j b ∈ Tri :=
  ⟨isTri_sig hb hb0, by rw [sig_inv hb hb0]; exact isTri_sig (inv_mem hb) (inv_ne_zero hb0)⟩

/-- The triangular automorphisms fixing every variable outside the finite set `S`. -/
def B (S : Finset ℚ) : Subgroup (RingAut K) where
  carrier := {τ | τ ∈ Tri ∧ ∀ i, i ∉ S → τ (t i) = t i}
  mul_mem' := fun ha hb =>
    ⟨mul_mem ha.1 hb.1, fun i hi => by rw [RingAut.mul_apply, hb.2 i hi, ha.2 i hi]⟩
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  inv_mem' := fun {τ} ha => ⟨inv_mem ha.1, fun i hi => by
    conv_lhs => rw [← ha.2 i hi]
    exact τ.symm_apply_apply (t i)⟩

theorem B_mono {S S' : Finset ℚ} (h : S ⊆ S') : B S ≤ B S' :=
  fun _ hτ => ⟨hτ.1, fun i hi => hτ.2 i (fun his => hi (h his))⟩

theorem B_empty : B ∅ = ⊥ := by
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  exact ringAut_ext_t (fun i => hτ.2 i (Finset.notMem_empty i))

/-- If no index below `m` lies in `S`, then any two elements of `B S` commute on `t m`. -/
theorem B_comm_apply {S : Finset ℚ} {m : ℚ} (hm : ∀ i, i < m → i ∉ S) {σ τ : RingAut K}
    (hσ : σ ∈ B S) (hτ : τ ∈ B S) : σ (τ (t m)) = τ (σ (t m)) := by
  obtain ⟨c, hc, h⟩ := hσ.1.1.2 m
  obtain ⟨d, hd, h'⟩ := hτ.1.1.2 m
  have fσ : σ d = d := fix_below (fun i hi => hσ.2 i (hm i hi)) hd
  have fτ : τ c = c := fix_below (fun i hi => hτ.2 i (hm i hi)) hc
  rw [h, h', map_mul, map_mul, h, h', fσ, fτ]
  ring

/-- Every commutator of elements of `B (insert a S)` lies in `B S`, when `a` is below `S`. -/
theorem commutator_mem_B {S : Finset ℚ} {a : ℚ} (ha : ∀ x ∈ S, a < x) {σ τ : RingAut K}
    (hσ : σ ∈ B (insert a S)) (hτ : τ ∈ B (insert a S)) : ⁅σ, τ⁆ ∈ B S := by
  have hm : ∀ i, i < a → i ∉ insert a S := by
    intro i hi his
    rcases Finset.mem_insert.1 his with rfl | his
    · exact lt_irrefl _ hi
    · exact lt_asymm hi (ha i his)
  have hmem : ⁅σ, τ⁆ ∈ B (insert a S) := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hσ hτ) (inv_mem hσ)) (inv_mem hτ)
  refine ⟨hmem.1, fun i hi => ?_⟩
  rcases eq_or_ne i a with rfl | hia
  · have h1 : σ⁻¹ (τ⁻¹ (t i)) = τ⁻¹ (σ⁻¹ (t i)) := B_comm_apply hm (inv_mem hσ) (inv_mem hτ)
    have h2 : ⁅σ, τ⁆ (t i) = (σ * τ * (τ⁻¹ * σ⁻¹)) (t i) := by
      rw [commutatorElement_def]
      simp only [RingAut.mul_apply]
      rw [h1]
    have h3 : σ * τ * (τ⁻¹ * σ⁻¹) = 1 := by group
    rw [h2, h3, RingAut.one_apply]
  · exact hmem.2 i (fun h => (Finset.mem_insert.1 h).elim hia hi)

/-- Lemma 4.1, soluble part: each `B S` is soluble. -/
theorem B_solvable (S : Finset ℚ) : Group.IsSolvable (B S) := by
  induction S using Finset.induction_on_min with
  | empty =>
    have : Subsingleton (B ∅) := by
      rw [B_empty]
      infer_instance
    infer_instance
  | insert a s ha ih =>
    have hle : B s ≤ B (insert a s) := B_mono (Finset.subset_insert a s)
    refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle)
      (Abelianization.of (G := B (insert a s))) ?_
    rw [Abelianization.ker_of, commutator, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    exact ⟨⟨⁅g₁.1, g₂.1⁆, commutator_mem_B ha g₁.2 g₂.2⟩, Subtype.ext rfl⟩

/-- The triangular automorphisms of finite support. -/
def Tbig : Subgroup (RingAut K) where
  carrier := {τ | ∃ S : Finset ℚ, τ ∈ B S}
  mul_mem' := by
    rintro σ τ ⟨S, hS⟩ ⟨S', hS'⟩
    exact ⟨S ∪ S', mul_mem (B_mono Finset.subset_union_left hS)
      (B_mono Finset.subset_union_right hS')⟩
  one_mem' := ⟨∅, one_mem _⟩
  inv_mem' := by
    rintro σ ⟨S, hS⟩
    exact ⟨S, inv_mem hS⟩

theorem sig_mem_Tbig {j : ℚ} {b : K} (hb : b ∈ below j) (hb0 : b ≠ 0) : sig j b ∈ Tbig :=
  ⟨{j}, sig_mem_Tri hb hb0, fun _ hi => sig_t_of_ne b (fun h => hi (Finset.mem_singleton.2 h))⟩

/-- Lemma 4.1: the group of triangular automorphisms of finite support is locally soluble. -/
theorem Tbig_locallySolvable : LocallySolvable Tbig := by
  classical
  refine locallySolvable_of_forall_exists _ (fun s hs => ?_)
  have key : ∃ S : Finset ℚ, (s : Set (RingAut K)) ⊆ B S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | insert a s _ ih =>
      obtain ⟨S, hS⟩ := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      obtain ⟨S', hS'⟩ := hs (Finset.mem_insert_self a s)
      refine ⟨S ∪ S', fun x hx => ?_⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
      · exact B_mono Finset.subset_union_right hS'
      · exact B_mono Finset.subset_union_left (hS hx)
  obtain ⟨S, hS⟩ := key
  exact ⟨B S, B_solvable S, hS⟩

end

end Fomin971
