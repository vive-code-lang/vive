-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Collection.Ring.Member.Reader
import Vive.Core.Reference.Library.Collection.Ring.Methods
import Vive.Core.Reference.Library.WordDeque.Methods

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library

private def anchor : String → String
  | "deque_iter" | "deque_range" | "deque_iter_len" | "deque_iter_next" | "deque_iter_next_back"
  | "deque_runs" | "deque_run_len" | "deque_run_get" => "S-LOAN-003"
  | "deque_reserve" | "deque_reserve_exact" | "deque_shrink_to" | "deque_shrink_to_fit" => "S-LIBRARY-038"
  | "deque_insert" | "deque_remove" | "deque_swap_remove_front" | "deque_swap_remove_back" => "S-LIBRARY-040"
  | "deque_rotate_left" | "deque_rotate_right" | "deque_swap" | "deque_make_contiguous"
  | "deque_clear" | "deque_truncate" => "S-LIBRARY-041"
  | "deque_resize_copy" => "VC-007"
  | _ => "S-LIBRARY-030"

/-- Imported receivers keep their full nominal identity. The selected
    instance proposes a method. Its reader must prove the caller itself. -/
def dequeCaller? (p : Checked) (proc : CheckedProc) (name : String) (types : List Ty) :
    Option JsonOutput.Value := do
  let some method := WordDeque.Methods.select (some (p,proc.decl)) name types <|>
    Collection.Ring.Methods.registry name types <|>
    Collection.Ring.Member.select proc.decl name types | none
  let result ← method? p proc method
  return operation (anchor name) (name.replace "deque_" "deque.") result

end Vive.Compiler.Coverage.Libraries
