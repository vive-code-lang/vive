-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Capture
import ViveProofs.Libraries.Resident.Cached.Forward

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

def name (mode : Bool) := if mode then "slice_sort_by_cached_key_with_settlement" else "slice_sort_by_cached_key"

def reader (mode : Bool) : Reader :=
  ⟨name mode,fun rs p q => Header rs p q mode,fun rs p q => inspect rs p q mode⟩

def family : Family := ⟨reader false,reader true,[Forward.reader]⟩
abbrev applies := family.applies
abbrev Verified := family.Verified
abbrev Certificate := family.Certificate
abbrev check := family.check
abbrev certify := family.certify

theorem Verified.forward (g : Verified rs p q) : Family.Found Forward.reader rs p q :=
  g.extra _ (List.mem_singleton_self _)

end ViveProofs.Libraries.Resident.Cached
