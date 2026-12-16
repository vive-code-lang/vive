-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Span.Model
import Vive.C.Scalar.Ordered.Runtime.Parser

/-! Read the complete helper, including its parameter list, each
    early return, the arguments and destination of the nested call,
    and the expression returned after the final guard. -/
namespace Vive.C.Scalar.Ordered.Span.Parser
open Read
open Vive.C.Views.Runtime (Body)

private def condition := arg "if (" <* skip ")"

private def prefix_ : Read (Body → Function) := do
  let empty ← condition <* skip "return true;"
  let subtract ← after "uint64_t first;" condition
  let invalid ← after "{" condition
  let first ← arg "return false; first ="
  let overflow ← after "; } else {" condition
  let start ← arg "return false; if (!vv_rt_loop_offset("
  let sign ← arg ","
  let offset ← arg ","
  skip ", &first)) return false; }"
  return Function.mk empty subtract invalid first overflow start sign offset

def read (header : String) : Option Function := do
  let params := "uint64_t count, uint64_t extent, uint64_t width, uint64_t base, bool subtract_base, uint64_t scale,
    bool subtract_offset, uint64_t offset, bool down, uint64_t step"
  let (body,ts) ← prefix_ (← Header.functionTokens header "vv_rt_loop_span" params)
  return body (← Runtime.Parser.finish ts)

end Vive.C.Scalar.Ordered.Span.Parser
