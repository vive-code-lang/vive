-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorSplice.Close

namespace ViveProofs.Libraries.Authored.Catalog.VectorSplice
open Vive.Core.Reference.Library

def endpoint (back : Bool) : Rule :=
  let side := if back then "last" else "first"
  rule "VectorSplice.observe" "An open splice"
    ("Takes the " ++ side ++ " unread displaced element")
    "An exhausted splice is unchanged and the item slot stays vacant"
    "Preserves the other elements, both capacities and memory" "constant"
    (VectorSplice.observe (.pop back)) (VectorSplice.Observe.read? (.pop back))

def count : Rule :=
  rule "VectorSplice.observe" "A shared splice reference"
    "Returns the unread count as a word" "Always succeeds"
    "Preserves the splice and memory" "constant"
    (VectorSplice.observe .length) (VectorSplice.Observe.read? .length)

private def ready :=
  "A splice with the result already installed or a valid cut and enough reserved room for the donor"

def recover : Rule :=
  rule "VectorSplice.finish" (ready ++ " and a word count of displaced elements")
    "Returns the installed vector or inserts the replacement at the cut in order"
    "Retains the whole splice when displaced elements remain"
    "Frees the unused backing on success without requesting storage" "result length"
    VectorSplice.finish VectorSplice.Finish.read?

def settle : Rule :=
  rule "VectorSplice.close" (ready ++ ", with disposable elements")
    "Drops the unread displaced elements from the front and returns the same vector as finish"
    "Always succeeds" "Records the releases in order and frees the unused backing"
    "result length plus unread count" VectorSplice.close VectorSplice.Close.read?

def registry : Registry
  | "vector_splice_len",[_] => some count
  | "vector_splice_next",[_] => some (endpoint false)
  | "vector_splice_next_back",[_] => some (endpoint true)
  | "vector_splice_finish_empty",[_] => some recover
  | "vector_splice_close",[_] => some settle
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.VectorSplice
