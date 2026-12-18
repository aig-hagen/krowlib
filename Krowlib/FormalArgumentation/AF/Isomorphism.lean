/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Basic
public import Mathlib.Data.Set.Function

/-!
# Isomorphisms of argumentation frameworks

Two frameworks are isomorphic if they differ only in the names of their arguments.

## Main definitions

* `AF.IsIsomorphism m F G`: `m` is a bijection between the arguments of `F` and those of `G` that
  preserves and reflects attacks. van der Torre, Vesic (2018), Definition 4.1.

## Main results

* `AF.IsIsomorphism.exists_image_eq`: every set of arguments of `G` is the image of a set of
  arguments of `F`.
* `AF.IsIsomorphism.mem_attacked_image_iff`, `AF.IsIsomorphism.range_image`: isomorphisms preserve
  the attacked arguments and the range of a set.

## Implementation notes

* An isomorphism is a function `m : U → V` on the whole universe, of which only the values on
  `F.args` matter. This avoids working with the arguments of a framework as a subtype.
* `F` and `G` may live in different universes, e.g. to move an example from `Fin n` to another type.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

namespace AF

variable {U V : Type*} {F : AF U} {G : AF V} {m : U → V} {S T : Set U} {a : U}

/-- `m` is an isomorphism from `F` to `G`: a bijection between their arguments such that `a` attacks
`b` in `F` iff `m a` attacks `m b` in `G`.
van der Torre, Vesic (2018), Definition 4.1; Baroni, Giacomin (2007), Definition 6.

Deviation: in the papers `m` is only defined on the arguments of `F`; here it is defined on all of
`U`, and its values outside `F.args` are ignored. The papers also assume `F` and `G` to be finite;
here they are arbitrary. -/
structure IsIsomorphism (m : U → V) (F : AF U) (G : AF V) : Prop where
  /-- `m` is a bijection between the arguments of `F` and those of `G`. -/
  bijOn : BijOn m F.args G.args
  /-- `m` preserves and reflects attacks. -/
  attacks_iff : ∀ a ∈ F.args, ∀ b ∈ F.args, F.Attacks a b ↔ G.Attacks (m a) (m b)

namespace IsIsomorphism

/-! ### Sets of arguments -/

/-- The image of a set of arguments of `F` is a set of arguments of `G`. -/
theorem image_subset_args (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) : m '' S ⊆ G.args :=
  (image_mono hS).trans hm.bijOn.image_eq.subset

/-- Every set of arguments of `G` is the image of a set of arguments of `F`. -/
theorem exists_image_eq (hm : IsIsomorphism m F G) {T : Set V} (hT : T ⊆ G.args) :
    ∃ S ⊆ F.args, m '' S = T := by
  refine ⟨F.args ∩ m ⁻¹' T, inter_subset_left, ?_⟩
  rw [image_inter_preimage, hm.bijOn.image_eq, inter_eq_right.2 hT]

/-- `m a` belongs to the image of `S` iff `a` belongs to `S`. -/
theorem mem_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) (ha : a ∈ F.args) :
    m a ∈ m '' S ↔ a ∈ S :=
  hm.bijOn.injOn.mem_image_iff hS ha

/-- Isomorphisms preserve and reflect inclusion, as needed for maximal extensions. -/
theorem image_subset_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) (hT : T ⊆ F.args) :
    m '' S ⊆ m '' T ↔ S ⊆ T :=
  hm.bijOn.injOn.image_subset_image_iff hS hT

/-! ### Attacked arguments and range -/

/-- `m a` is attacked by the image of `S` iff `a` is attacked by `S`. -/
theorem mem_attacked_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) (ha : a ∈ F.args) :
    m a ∈ (m '' S)⁺_G ↔ a ∈ S⁺_F := by
  simp only [mem_attacked, exists_mem_image]
  exact exists_congr fun b ↦ and_congr_right fun hb ↦ (hm.attacks_iff b (hS hb) a ha).symm

/-- The range of the image of `S` is the image of the range of `S`. -/
theorem range_image (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    (m '' S)⊕_G = m '' S⊕_F := by
  ext c
  constructor
  · intro hc
    obtain ⟨a, ha, rfl⟩ := hm.bijOn.surjOn (range_subset_args (hm.image_subset_args hS) hc)
    exact mem_image_of_mem m
      (hc.imp (hm.mem_image_iff hS ha).1 (hm.mem_attacked_image_iff hS ha).1)
  · rintro ⟨a, ha, rfl⟩
    exact ha.imp (mem_image_of_mem m)
      (hm.mem_attacked_image_iff hS (range_subset_args hS ha)).2

end IsIsomorphism

end AF
