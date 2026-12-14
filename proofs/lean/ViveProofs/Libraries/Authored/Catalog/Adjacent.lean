-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.VectorDedup.Steps
import Vive.Core.Reference.Library.VectorDedup.Recovery
import Vive.Compiler.Correspondence.Equality

namespace ViveProofs.Libraries.Authored.Catalog.Adjacent
open Vive.Core Reference.Library
open VectorDedup

private def transfer {I : Type} (name input result failure : String) (spec : I → Adapter.Call)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Adapter.Implementation spec p q))
    (units := "constant") :=
  rule ("Vive.Core.Reference.Library.VectorDedup."++name) input result failure
    "Preserves the allocation, its capacity and memory. No resident is released." units spec reader

private def scan := "A scan with a committed prefix, a vacancy for its earlier resident and an unread suffix"
private def pair := "A comparison with two vacancies and caller-supplied residents"

def method : String → Option Rule
  | "vector_dedup_by" => some (transfer "begin_" "A vector of arbitrary residents"
      "Holds the first resident for comparison" "Empty input returns the original vector" begin_ begin?)
  | "vector_dedup_pair" => some (transfer "next" scan
      "Yields the comparison, the next resident, then the earlier resident"
      "Exhaustion returns the intact scan" next next?)
  | "vector_dedup_same" => some (transfer "same" pair
      "Holds the supplied earlier resident. The caller keeps the later duplicate." "Always succeeds" same same?)
  | "vector_dedup_distinct" => some (transfer "distinct" pair
      "Appends the earlier resident to the committed prefix and holds the later one"
      "Always succeeds" distinct distinct?)
  | "vector_dedup_finish" => some (transfer "finish" scan
      "Recovers the committed prefix, the earlier resident and the unread suffix in order"
      "Always succeeds" finish finish? "unread residents")
  | _ => none

end ViveProofs.Libraries.Authored.Catalog.Adjacent
