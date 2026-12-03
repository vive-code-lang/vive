-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Executable
import ViveProofs.Exports.Hosted
import ViveProofs.Exports.Peeling
import ViveProofs.Exports.Target

/-! Guarantees for a public C export of one concrete Vive procedure.
    `Exports.emission` traces every successful export. On scalar
    definitions `Exports.certify` also proves observable equivalence
    with the expanded source at the public result pointer.
    `Exports.Document` establishes the same result for the independent
    lexical interpreter of an original text or file graph. -/
