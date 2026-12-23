/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Admissible
public import Krowlib.FormalArgumentation.AF.Equivalence.Grounded

/-!
# Strong equivalence under complete semantics

An attack between two different self-attacking arguments never matters for complete extensions, no
matter how the framework is extended: neither of the two can be in a conflict-free set, so the
attacker defends nothing and the attacked argument need not be defended. Removing these attacks
gives the c-kernel, and two frameworks are strongly equivalent under complete semantics iff their
c-kernels are equal.

## Main definitions

* `AF.completeKernel F`: the c-kernel of `F`. Oikarinen, Woltran (2011), Definition 6.

## Main results

* `AF.completeKernel_eq_iff`: two frameworks have the same c-kernel iff they have the same a-kernel
  and the same g-kernel. Oikarinen, Woltran (2011), Lemma 9.
* `AF.isComplete_completeKernel_iff`: `F` and its c-kernel have the same complete extensions.
  Oikarinen, Woltran (2011), Lemma 10.
* `AF.completeKernel_sup_eq_of_completeKernel_eq`: equality of c-kernels is preserved when both
  frameworks are extended by the same framework. Oikarinen, Woltran (2011), Lemma 11.
* `AF.stronglyEquivalent_complete_of_completeKernel_eq`: frameworks with the same c-kernel are
  strongly equivalent under complete semantics, without assuming a fresh argument.
* `AF.completeKernel_eq_iff_stronglyEquivalent`: two frameworks have the same c-kernel iff they are
  strongly equivalent under complete semantics. Oikarinen, Woltran (2011), Theorem 4.

## Implementation notes

* Oikarinen, Woltran (2011), Lemma 8, is the direction "⇒" of `AF.completeKernel_eq_iff`, together
  with `AF.stableKernel_eq_of_admissibleKernel_eq` for the s-kernel.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, C. Spanring, *A study of unrestricted abstract argumentation frameworks*, IJCAI 2017.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {G : AF U} {S E : Set U} {a b : U}

/-! ### The c-kernel -/

/-- The c-kernel of `F`: an attack from `a` to a different argument `b` is removed if both `a` and
`b` attack themselves. Oikarinen, Woltran (2011), Definition 6. -/
def completeKernel : AF U where
  args := F.args
  att := F.att \ {(a, b) : U × U | a ≠ b ∧ (a, a) ∈ F.att ∧ (b, b) ∈ F.att}
  att_subset := sdiff_subset.trans F.att_subset

variable {F}

/-- The c-kernel has the same arguments as `F`. -/
@[simp] theorem completeKernel_args : F.completeKernel.args = F.args := rfl

/-- `a` attacks `b` in the c-kernel iff it does so in `F` and the attack is not removed: `a = b`, or
one of `a` and `b` does not attack itself. -/
theorem completeKernel_attacks :
    F.completeKernel.Attacks a b ↔
      F.Attacks a b ∧ (a = b ∨ ¬F.Attacks a a ∨ ¬F.Attacks b b) := by
  -- The condition on the right is the negation of the one for removing `(a, b)`.
  simp only [completeKernel, attacks_iff, mem_sdiff, mem_ofPred_eq]
  tauto

/-- The c-kernel keeps all self-attacks. -/
@[simp] theorem completeKernel_attacks_self :
    F.completeKernel.Attacks a a ↔ F.Attacks a a := by
  -- Only attacks between different arguments are removed.
  simp [completeKernel_attacks]

/-- Two frameworks have the same c-kernel iff they have the same a-kernel and the same g-kernel.
Oikarinen, Woltran (2011), Lemma 9; "⇒" is Lemma 8 for the a-kernel and the g-kernel. -/
theorem completeKernel_eq_iff :
    F.completeKernel = G.completeKernel ↔
      F.admissibleKernel = G.admissibleKernel ∧ F.groundedKernel = G.groundedKernel := by
  constructor
  · -- "⇒": the c-kernels have the same arguments and attacks, in particular the same self-attacks.
    intro h
    have hargs : F.args = G.args := by rw [← completeKernel_args, h, completeKernel_args]
    have hker (a b : U) :
        F.completeKernel.Attacks a b ↔ G.completeKernel.Attacks a b := by rw [h]
    have hself (a : U) : F.Attacks a a ↔ G.Attacks a a := by simpa using hker a a
    simp only [completeKernel_attacks] at hker
    constructor
    · -- The a-kernel only removes attacks from a self-attacking `a` to `b`. If `b` attacks itself,
      -- both a-kernels remove `(a, b)`. Otherwise both c-kernels keep `(a, b)` and `(b, a)`.
      ext p
      · simp [hargs]
      · obtain ⟨a, b⟩ := p
        change F.admissibleKernel.Attacks a b ↔ G.admissibleKernel.Attacks a b
        rw [admissibleKernel_attacks, admissibleKernel_attacks, ← hself a, ← hself b]
        have hab := hker a b
        have hba := hker b a
        rw [← hself a, ← hself b] at hab hba
        by_cases haa : F.Attacks a a <;> by_cases hbb : F.Attacks b b <;> simp_all
    · -- The same argument for the g-kernel, with the roles of `a` and `b` exchanged.
      ext p
      · simp [hargs]
      · obtain ⟨a, b⟩ := p
        change F.groundedKernel.Attacks a b ↔ G.groundedKernel.Attacks a b
        rw [groundedKernel_attacks, groundedKernel_attacks, ← hself a, ← hself b]
        have hab := hker a b
        have hba := hker b a
        rw [← hself a, ← hself b] at hab hba
        by_cases haa : F.Attacks a a <;> by_cases hbb : F.Attacks b b <;> simp_all
  · -- "⇐": the a-kernels have the same arguments and self-attacks.
    rintro ⟨hak, hgk⟩
    have hargs : F.args = G.args := by rw [← admissibleKernel_args, hak, admissibleKernel_args]
    have hself (a : U) : F.Attacks a a ↔ G.Attacks a a := by
      rw [← admissibleKernel_attacks_self, hak, admissibleKernel_attacks_self]
    ext p
    · simp [hargs]
    · obtain ⟨a, b⟩ := p
      change F.completeKernel.Attacks a b ↔ G.completeKernel.Attacks a b
      -- If `a` does not attack itself, the a-kernels keep `(a, b)`. If `b` does not attack itself,
      -- the g-kernels keep it. Otherwise it is a self-attack or removed in both c-kernels.
      have hab : F.admissibleKernel.Attacks a b ↔ G.admissibleKernel.Attacks a b := by rw [hak]
      have hab' : F.groundedKernel.Attacks a b ↔ G.groundedKernel.Attacks a b := by rw [hgk]
      rw [admissibleKernel_attacks, admissibleKernel_attacks] at hab
      rw [groundedKernel_attacks, groundedKernel_attacks] at hab'
      rw [completeKernel_attacks, completeKernel_attacks]
      rw [← hself a, ← hself b] at hab hab' ⊢
      by_cases heq : a = b
      · subst heq
        simp [hself a]
      · by_cases haa : F.Attacks a a <;> by_cases hbb : F.Attacks b b <;> simp_all

/-! ### The c-kernel has the same complete extensions -/

/-- `F` and its c-kernel have the same complete extensions.
Oikarinen, Woltran (2011), Lemma 10. -/
theorem isComplete_completeKernel_iff : F.completeKernel.IsComplete E ↔ F.IsComplete E := by
  -- `F` and its c-kernel have the same conflict-free sets.
  have hcf_iff : F.completeKernel.IsConflictFree E ↔ F.IsConflictFree E := by
    constructor
    · -- "⇒": members of `E` do not attack themselves, so the c-kernel keeps all attacks between
      -- them.
      exact fun hcf ↦ ⟨hcf.subset_args, fun a ha b hb hab ↦ hcf.not_attacks a ha b hb
        (completeKernel_attacks.2 ⟨hab, Or.inr (Or.inl fun haa ↦
          hcf.not_attacks a ha a ha (completeKernel_attacks_self.2 haa))⟩)⟩
    · -- "⇐": the c-kernel has fewer attacks than `F`.
      exact fun hcf ↦ ⟨hcf.subset_args, fun a ha b hb hab ↦
        hcf.not_attacks a ha b hb (completeKernel_attacks.1 hab).1⟩
  -- A conflict-free set defends the same arguments in `F` and in its c-kernel.
  have hdef (hcf : F.IsConflictFree E) (a : U) :
      F.completeKernel.Defends E a ↔ F.Defends E a := by
    -- Members of `E` do not attack themselves, so the c-kernel keeps all their attacks.
    have hE {c b : U} (hc : c ∈ E) (hcb : F.Attacks c b) : F.completeKernel.Attacks c b :=
      completeKernel_attacks.2 ⟨hcb, Or.inr (Or.inl (hcf.not_attacks c hc c hc))⟩
    constructor
    · -- "⇒": let `b` attack `a` in `F`.
      intro hdef b hba
      by_cases haa : F.Attacks a a
      · -- If `a` attacks itself, then some `c ∈ E` attacks `a`. The c-kernel keeps this attack, so
        -- some `d ∈ E` attacks `c`, which is impossible, since `E` is conflict-free.
        obtain ⟨c, hc, hca⟩ := hdef a (completeKernel_attacks_self.2 haa)
        obtain ⟨d, hd, hdc⟩ := hdef c hca
        exact (hcf.not_attacks d hd c hc (completeKernel_attacks.1 hdc).1).elim
      · -- Otherwise the c-kernel keeps `(b, a)`, so some `c ∈ E` attacks `b`.
        obtain ⟨c, hc, hcb⟩ := hdef b (completeKernel_attacks.2 ⟨hba, Or.inr (Or.inr haa)⟩)
        exact ⟨c, hc, (completeKernel_attacks.1 hcb).1⟩
    · -- "⇐": an attacker of `a` in the c-kernel is one in `F`, and the attacks of `E` are kept.
      intro hdef b hba
      obtain ⟨c, hc, hcb⟩ := hdef b (completeKernel_attacks.1 hba).1
      exact ⟨c, hc, hE hc hcb⟩
  constructor
  · -- "⇒": `E` is conflict-free in `F` and contains exactly the arguments it defends.
    intro hco
    have hcf := hcf_iff.1 hco.isAdmissible.isConflictFree
    exact ⟨⟨hcf, fun a ha ↦ (hdef hcf a).1 (hco.isAdmissible.defends a ha)⟩,
      fun a ha h ↦ hco.mem_of_defends a ha ((hdef hcf a).2 h)⟩
  · -- "⇐": the same argument in the other direction.
    intro hco
    have hcf := hco.isAdmissible.isConflictFree
    exact ⟨⟨hcf_iff.2 hcf, fun a ha ↦ (hdef hcf a).2 (hco.isAdmissible.defends a ha)⟩,
      fun a ha h ↦ hco.mem_of_defends a ha ((hdef hcf a).1 h)⟩

/-! ### The characterization of strong equivalence -/

/-- If `F` and `G` have the same c-kernel, then so do `F ⊔ H` and `G ⊔ H`.
Oikarinen, Woltran (2011), Lemma 11. -/
theorem completeKernel_sup_eq_of_completeKernel_eq (h : F.completeKernel = G.completeKernel)
    (H : AF U) : (F ⊔ H).completeKernel = (G ⊔ H).completeKernel := by
  -- This holds for the a-kernel and the g-kernel, which together determine the c-kernel.
  obtain ⟨hak, hgk⟩ := completeKernel_eq_iff.1 h
  exact completeKernel_eq_iff.2 ⟨admissibleKernel_sup_eq_of_admissibleKernel_eq hak H,
    groundedKernel_sup_eq_of_groundedKernel_eq hgk H⟩

/-- Frameworks with the same c-kernel are strongly equivalent under complete semantics.
Oikarinen, Woltran (2011), Theorem 4, "only if". -/
theorem stronglyEquivalent_complete_of_completeKernel_eq
    (h : F.completeKernel = G.completeKernel) : F.StronglyEquivalent Semantics.complete G := by
  intro H
  ext E
  -- Go from `F ⊔ H` to its c-kernel, which is the one of `G ⊔ H`, and back to `G ⊔ H`.
  rw [Semantics.mem_complete, Semantics.mem_complete, ← isComplete_completeKernel_iff,
    completeKernel_sup_eq_of_completeKernel_eq h H, isComplete_completeKernel_iff]

/-- Frameworks with the same a-kernel that are strongly equivalent under grounded semantics have the
same c-kernel, if there is a fresh argument. This is used for the characterization below and for
Oikarinen, Woltran (2011), Theorem 5(2). -/
theorem completeKernel_eq_of_stronglyEquivalent_grounded (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args)
    (hak : F.admissibleKernel = G.admissibleKernel)
    (hgr : F.StronglyEquivalent Semantics.grounded G) : F.completeKernel = G.completeKernel := by
  -- `F` and `G` have the same arguments and self-attacks, and the same attacks on arguments that do
  -- not attack themselves.
  obtain ⟨hargs, hself, hatt⟩ := attacks_iff_of_stronglyEquivalent_grounded hfresh hgr
  ext p
  · simp [hargs]
  · obtain ⟨a, b⟩ := p
    change F.completeKernel.Attacks a b ↔ G.completeKernel.Attacks a b
    rw [completeKernel_attacks, completeKernel_attacks]
    by_cases hab : a = b
    · -- Self-attacks agree.
      subst hab
      simp [hself a]
    by_cases hbb : F.Attacks b b
    · by_cases haa : F.Attacks a a
      · -- If `a` and `b` attack themselves, `(a, b)` is removed in both c-kernels.
        simp [hab, haa, hbb, (hself a).1 haa, (hself b).1 hbb]
      · -- If `a` does not attack itself, the a-kernels keep `(a, b)`.
        have haaG := (hself a).not.1 haa
        have hker : F.admissibleKernel.Attacks a b ↔ G.admissibleKernel.Attacks a b := by rw [hak]
        simpa [admissibleKernel_attacks, haa, haaG] using hker
    · -- If `b` does not attack itself, `(a, b)` is an attack of both or of neither.
      simp [hatt a b hbb, hbb, (hself b).not.1 hbb]

/-- Two frameworks have the same c-kernel iff they are strongly equivalent under complete semantics,
if there is a fresh argument. Oikarinen, Woltran (2011), Theorem 4.

Note: the paper only considers finite frameworks, for which a fresh argument can always be chosen.
Here, the theorem assumes that some element of `U` is an argument of neither `F` nor `G`, as in
Baumann, Spanring (2017), Theorem 4(4). The paper's proof uses the characterization by the
g-kernel, `AF.groundedKernel_tfae`, which needs two fresh arguments. The second one is only used if
`a` does not attack itself, and then the a-kernel already determines whether `a` attacks `b`. -/
theorem completeKernel_eq_iff_stronglyEquivalent (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args) :
    F.completeKernel = G.completeKernel ↔ F.StronglyEquivalent Semantics.complete G := by
  refine ⟨stronglyEquivalent_complete_of_completeKernel_eq, fun h ↦ ?_⟩
  -- The same complete extensions give the same preferred and grounded extensions. So `F` and `G`
  -- have the same a-kernel and are strongly equivalent under grounded semantics.
  exact completeKernel_eq_of_stronglyEquivalent_grounded hfresh
    ((admissibleKernel_eq_iff_stronglyEquivalent (σ := .preferred) (by simp)).2 fun H ↦
      Equivalent.preferred_of_complete (h H))
    fun H ↦ Equivalent.grounded_of_complete (h H)

end AF
