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
open Read (skip after)
open Scalar.Header
open Runtime.Parser (chunk functionBody literal literals)

private def optionName : Read String := do
  let name ← after "if (!strcmp(argv[i]," literal
  guard (name.startsWith "--")
  skip ")"
  return name

private def flag : Read Flag := do
  let name ← optionName
  let value ← after ")" assignment
  skip "else"
  return (name,value)

def argumentLoop (ls : List String) : Option Kernel := do
  let conversion ← decimal ls
  functionBody ls "bool vv_rt_config" "int argc, char **argv" (tokenize := literals) do
    let defaults ← Read.many assignment
    skip "for (int i = 1; i < argc; i++) {"
    let opts ← Read.many flag
    let identity ← optionName
    skip "&& !vv_rt_allocation_policy.deny_identity && argc - i >= 3) {"
    skip "if (!decimal(argv[i+1], &vv_rt_allocation_policy.bank) ||"
    skip "!decimal(argv[i+2], &vv_rt_allocation_policy.epoch)) return false;"
    skip "vv_rt_allocation_policy.deny_identity = true; i += 2; } else return false; } return true;"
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
  functionBody header "static inline bool vv_rt_admits_allocation" "uint64_t bank, uint64_t epoch" do
    skip "return !vv_rt_allocation_policy.fail_all && !(vv_rt_allocation_policy.deny_identity &&"
    skip "vv_rt_allocation_policy.bank == bank && vv_rt_allocation_policy.epoch == epoch);"
  functionBody body "bool vv_rt_heap_enabled" "void"
    (skip "return !vv_rt_allocation_policy.fail_all;")
  functionBody body "bool vv_rt_allocation_allowed" "const struct vive_row *row, uint64_t count"
    (skip "return vv_rt_admits_allocation(row->bank, row->next) && count <= SIZE_MAX / sizeof(uint64_t);")

def read (src : Source) (mode : Bool) : Option Kernel := do
  let (header,body) ← Banking.Parser.units src mode
  allocator header body
  argumentLoop body

end Parser

end Vive.C.Service.Runtime.Configuration
