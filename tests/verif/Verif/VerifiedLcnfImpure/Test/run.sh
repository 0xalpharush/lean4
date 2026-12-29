#!/usr/bin/env bash
# Differential test: run the original impure passes on `Test/Samples.lean` (Dump), then replay every
# recorded invocation of a translated pass in the verified world and compare the outputs and the
# simple ground declarations that detectSimpleGround records (Check; saveImpure is not replayed), and
# check the inputs of `explicitRc` against its precondition (RcPreCheck) and its outputs against the
# ownership typing (RcCheckDump), that every reuse after explicitRc initializes all scalar fields and
# that every ctor and reuse is directly followed by sets that cover its fields from the output of
# toImpure up to the output of inferBorrow (CoverCheck), and that every reuse after explicitRc fills
# as many fields as its reset releases (SizeCheck), that every value flowing into an `erased` slot is erased (ErasedCheck), and that no
# annotated dec or cases and no unchecked inc or dec of a non-`object` type targets a reuse result
# (ReuseDecCheck), and that no uset or sset targets a variable with a uproj, sproj or reset of it in
# scope before explicitRc and expandResetReuse (SetCheck). TypeClaimCheck reports where binder types
# refine the type claims of the typed Impure level, and ImpureTypedCheck checks the typing of the output of
# toImpure that the impure passes assume and the typing invariant that they preserve up to
# explicitBoxing.
set -euo pipefail
cd "$(dirname "$0")/../../.."
lake build Verif.VerifiedLcnfImpure.Test.Samples Verif.VerifiedLcnfImpure.Test.Dump \
  Verif.VerifiedLcnfImpure.Test.Check Verif.VerifiedLcnfImpure.Test.RcCheckDump \
  Verif.VerifiedLcnfImpure.Test.RcPreCheck Verif.VerifiedLcnfImpure.Test.CoverCheck \
  Verif.VerifiedLcnfImpure.Test.SizeCheck Verif.VerifiedLcnfImpure.Test.ErasedCheck \
  Verif.VerifiedLcnfImpure.Test.ReuseDecCheck Verif.VerifiedLcnfImpure.Test.SetCheck \
  Verif.VerifiedLcnfImpure.Test.TypeClaimCheck Verif.VerifiedLcnfImpure.Test.ImpureTypedCheck
tmp="$(mktemp --suffix=.json)"
trap 'rm -f "$tmp"' EXIT
lake env lean --run Verif/VerifiedLcnfImpure/Test/Dump.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/Check.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/RcPreCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/RcCheckDump.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/CoverCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/SizeCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/ErasedCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/ReuseDecCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/SetCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/TypeClaimCheck.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/ImpureTypedCheck.lean "$tmp"
