/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.TM.TimeClasses

/-!
# Quasi-linear time

The classes QL and NQL of languages decided in deterministic and in nondeterministic quasi-linear
time `n · (log n)^O(1)` on multitape Turing machines, introduced by Schnorr (1978), Section 2. The
class NQL does not depend on the machine model: nondeterministic random access computers define the
same class by Gurevich and Shelah (1989), Theorem 2, which is not formalized here.

## Main definitions

* `TM.QL`, `TM.NQL`: deterministic and nondeterministic quasi-linear time, with the time bounds
  `TimeBound.quasiLinear k`.

## Main results

* `TM.QL_subset_NQL`, `TM.QL_subset_P`, `TM.NQL_subset_NP`.

## Implementation notes

* `NQL` bounds all computation paths. Schnorr (1978), Section 2, bounds a shortest accepting path;
  this is the union of the classes `NTIMEAccepting (quasiLinear k)`. It contains `NQL`
  (`TM.NQL_subset_iUnion_NTIMEAccepting`); that the two are equal is not formalized here.

## References

* C. P. Schnorr, *Satisfiability is quasilinear complete in NQL*, Journal of the ACM 25 (1978),
  136–145.
* Y. Gurevich, S. Shelah, *Nearly linear time*, Logic at Botik '89, LNCS 363, Springer (1989),
  108–118.
-/

@[expose] public section

namespace TM

open TimeBound

/-- QL: deterministic quasi-linear time. Schnorr (1978), Section 2.

Deviation: see `TimeBound.quasiLinear` for the form of the bound. -/
def QL : Set (Language Bool) := ⋃ k, DTIME (quasiLinear k)

/-- NQL: nondeterministic quasi-linear time. Schnorr (1978), Section 2.

Deviation: the time bound holds for all computation paths, not only for a shortest accepting
one; see `TimeBound.quasiLinear` for the form of the bound. -/
def NQL : Set (Language Bool) := ⋃ k, NTIME (quasiLinear k)

/-- **QL ⊆ NQL.** -/
theorem QL_subset_NQL : QL ⊆ NQL :=
  -- This holds for each exponent.
  Set.iUnion_mono fun k ↦ DTIME_subset_NTIME (quasiLinear k)

/-- **QL ⊆ P.** -/
theorem QL_subset_P : QL ⊆ P :=
  -- The bound with exponent `k` is at most `n ^ (k + 1)`.
  Set.iUnion_subset fun k ↦ DTIME_subset_P (a := 1) (k := k + 1) fun m ↦ by
    have := quasiLinear_le_pow k m
    omega

/-- **NQL ⊆ NP.** -/
theorem NQL_subset_NP : NQL ⊆ NP :=
  -- The bound with exponent `k` is at most `n ^ (k + 1)`.
  Set.iUnion_subset fun k ↦ NTIME_subset_NP (a := 1) (k := k + 1) fun m ↦ by
    have := quasiLinear_le_pow k m
    omega

/-- NQL is contained in the class defined by a bound on a shortest accepting path. -/
theorem NQL_subset_iUnion_NTIMEAccepting : NQL ⊆ ⋃ k, NTIMEAccepting (quasiLinear k) :=
  -- This holds for each exponent.
  Set.iUnion_mono fun k ↦ NTIME_subset_NTIMEAccepting (quasiLinear k)

end TM
