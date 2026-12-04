-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.PublicDomains.Reader
import ViveProofs.Expressions.PublicDomains.Package

/-!
# Result domains at the public host interface

`PublicDomains.file` and `.client` check an authored declaration
and its compiled host entry. `Issued.packet` proves that for
every host input, policy and fuel yielding a successful report,
its named outputs in order satisfy the declared Surface result
shape. Input binding and any required nested host schema follow
from the public runner. The result describes scalar domains,
all product fields, the selected variant tag and inactive
padding through `Lexical.Results.Holds`.

`PublicDomains.package` reads the logical imports of a manifest
and checks the host entry of the linked units. `PackageProof`
records any required input domains. For a split ABI,
`PackageProof.published` gives the logical packet, its selected
exit and the exact published fields. For the packet ABI,
`PackageProof.packet` states the result directly on the words
of the public report.
-/
