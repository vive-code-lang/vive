-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Peers

/-!
# The C statement selected at an effect boundary

Read the first prefix of the current block or its final transfer
when no prefix remains. A blocked request retains the parsed
transfer that is being retried.
-/
namespace Vive.C.Service.Body.Scheduling

abbrev Statement := Prefix ⊕ Last

def head (b : Block) : Statement :=
  match b.before with
  | p::_ => .inl p
  | [] => .inr b.last

def statement : Option Task → Option Statement
  | some (.active t .effect) => t.fetch.map head
  | some (.part _ b) => some (head b)
  | some (.blocked _ op .effect) => some (.inr op)
  | _ => none

end Vive.C.Service.Body.Scheduling
