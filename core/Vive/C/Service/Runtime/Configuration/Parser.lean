-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Parser.Literals
import Vive.C.Service.Runtime.Configuration.Syntax
import Vive.C.Service.Runtime.Banking.Source

/-!
# Reading scalar flags and decimal bounds from the C text

Tokenize the argument loop's ASCII string and character literals.
Read each Boolean assignment from its destination field and the
literal assigned to it. The comparison and base of strtoumax
determine the decimal conversion.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

namespace Parser
open Read (skip after number)
open Runtime.Parser (functionBody literals)

def decimal (ls : List String) : Option Decimal :=
  functionBody ls "static bool decimal" "const char *text, uint64_t *out" (tokenize := literals) do
    let lo ← after "if (*text <" number
    let hi ← after "|| *text >" number
    guard (lo < 128 && hi < 128)
    skip ") return false; char *end; errno = 0;"
    let base ← after "uintmax_t value = strtoumax(text, &end," number
    skip "); if (*end || errno || value > UINT64_MAX) return false; *out = value; return true;"
    return ⟨lo.toUInt32,hi.toUInt32,base⟩

private def field : Read Bit
  | .name "vv_rt_branch" :: rest => some (.branch,rest)
  | .name "vv_rt_cancel" :: rest => some (.cancel,rest)
  | .name "vv_rt_ack" :: rest => some (.ack,rest)
  | .name "vv_rt_delivered" :: rest => some (.deliver,rest)
  | .name "vv_rt_channel_io_ok" :: rest => some (.channelIO,rest)
  | .name "vv_rt_allocation_policy" :: .symbol "." :: .name "fail_all" :: rest => some (.failAll,rest)
  | .name "vv_rt_allocation_policy" :: .symbol "." :: .name "deny_identity" :: rest => some (.denyIdentity,rest)
  | _ => none

def assignment : Read Assignment := do
  let f ← field
  let val ← after "=" Read.named
  guard (val == "false" || val == "true")
  skip ";"
  return (f,val == "true")

end Parser

end Vive.C.Service.Runtime.Configuration
