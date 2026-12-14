-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Default
import ViveProofs.Libraries.Resident.Capture

namespace ViveProofs.Libraries.Resident.Stable

def family : Family := Ordered.family "slice_sort" [] read Sorting.inspect

abbrev naturalName := family.ordinary.name
abbrev policyName := family.supplied.name
abbrev NaturalWorker := family.ordinary.Witness
abbrev PolicyWorker := family.supplied.Witness []
abbrev natural? : ∀ rs p q, Option (NaturalWorker rs p q) := family.ordinary.inspect
abbrev policy? : ∀ p q, Option (PolicyWorker p q) := family.supplied.inspect []
abbrev applies := family.applies
abbrev Verified := family.Verified
abbrev Certificate := family.Certificate
abbrev check := family.check
abbrev certify := family.certify

end ViveProofs.Libraries.Resident.Stable
