-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Growth

/-!
# Retained locators and the Core scheduler

VC-006 gives a weak locator meaning through a realm and a current owner.
`BankLifetime.capture` observes the same physical row that `runBank`
passes to `System.exec`. `has_iff` recovers the actual slot, token and
array needed by the ordinary instructions. The realm comes from the
observer. Access rights still come from the checked operation.

`Issuer.issued` relates a concrete allocation to its bank generation
and the scheduler's receipt table. `Locates.move` follows that identity
to its new slot. `Locates.store`, `Locates.reserve` and `Payload.step`
describe the array and extent after an edit. `Retired.reuse` applies to
a generation strictly below the bank's next cursor. The relation
`Issued.past` establishes this premise for scheduler allocations.
-/
