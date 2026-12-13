-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Parser

/-!
# Reading the active configuration function and allocation policy

The body determines the option spellings and updates. It must
consume the same two argv positions as the parsed denial operands,
advance over both positions and reject duplicate selections.
The policy reader checks the unsigned fields, Boolean switches
and the size_t bound applied to allocation counts.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

abbrev Source := Banking.Source

namespace Parser
open Scalar (Tokens)
open Scalar.Header
open Runtime.Parser (chunk definition literal literals)

private def denial (ts : Tokens) : Option Unit := do
  let ts ← consume "&& !vv_rt_allocation_policy.deny_identity && argc - i >= 3) {" ts
  let ts ← consume "if (!decimal(argv[i+1], &vv_rt_allocation_policy.bank) ||" ts
  let ts ← consume "!decimal(argv[i+2], &vv_rt_allocation_policy.epoch)) return false;" ts
  complete "vv_rt_allocation_policy.deny_identity = true; i += 2; } else return false; } return true; }" ts

private def branches : Nat → Tokens → Option (List Flag × String)
  | 0,_ => none
  | k+1,ts => do
    let (name,ts) ← literal (← consume "if (!strcmp(argv[i]," ts)
    guard (name.startsWith "--")
    let ts ← consume ")" ts
    if let some ts := consume ")" ts then
      let (value,ts) ← assignment ts
      let (flags,key) ← branches k (← consume "else" ts)
      return ((name,value)::flags,key)
    denial ts
    return ([],name)

def argumentLoop (ls : List String) : Option Kernel := do
  let conversion ← decimal ls
  let ts ← definition ls "bool vv_rt_config" "int argc, char **argv" literals
  let (defaults,ts) := initial ts.length ts
  let ts ← consume "for (int i = 1; i < argc; i++) {" ts
  let (opts,identity) ← branches ts.length ts
  return ⟨defaults,opts,identity,conversion⟩

private def globals (ls : List String) : Option Unit := do
  let branch ← ls.find? (·.startsWith "extern bool vv_rt_branch")
  complete "extern bool vv_rt_branch;" (← Scalar.Lexer.tokenize branch)
  let bits ← ls.find? (·.startsWith "extern bool vv_rt_cancel")
  complete "extern bool vv_rt_cancel, vv_rt_ack, vv_rt_delivered, vv_rt_channel_io_ok;" (← Scalar.Lexer.tokenize bits)
  let ts ← chunk ls "struct vv_rt_allocation_policy {"
  complete "struct vv_rt_allocation_policy { bool fail_all, deny_identity; uint64_t bank, epoch; };" ts

def allocator (header body : List String) : Option Unit := do
  globals header
  let ts ← definition header "static inline bool vv_admits_allocation" "uint64_t bank, uint64_t epoch"
  let ts ← consume "return !vv_rt_allocation_policy.fail_all && !(vv_rt_allocation_policy.deny_identity &&" ts
  complete "vv_rt_allocation_policy.bank == bank && vv_rt_allocation_policy.epoch == epoch); }" ts
  let ts ← definition body "bool vv_rt_heap_enabled" "void"
  complete "return !vv_rt_allocation_policy.fail_all; }" ts
  let ts ← definition body "bool vv_rt_allocation_allowed" "const struct vive_row *row, uint64_t count"
  complete "return vv_admits_allocation(row->bank, row->next) && count <= SIZE_MAX / sizeof(uint64_t); }" ts

def read (src : Source) (mode : Bool) : Option Kernel := do
  let (header,body) ← Banking.Parser.units src mode
  allocator header body
  argumentLoop body

end Parser

end Vive.C.Service.Runtime.Configuration
