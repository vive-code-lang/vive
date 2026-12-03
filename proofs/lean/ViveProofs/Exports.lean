-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Executable
import ViveProofs.Exports.Hosted
import ViveProofs.Exports.Peeling
import ViveProofs.Exports.Motion
import ViveProofs.Exports.Conversion.BFloat16
import ViveProofs.Exports.Conversion.Binary16
import ViveProofs.Exports.Conversion.Order
import ViveProofs.Exports.Target

/-! Guarantees for a public C export of one concrete Vive procedure.
    `Exports.emission` traces every successful export. On scalar
    definitions `Exports.certify` also proves observable equivalence
    with the expanded source at the public result pointer.
    `Exports.Document` establishes the same result for the independent
    lexical interpreter of an original text or file graph.
    `Exports.Conversion.bfloat_widen` and `bfloat_narrow` give the exact
    caller store of public bfloat16 conversions on every input word. -/
