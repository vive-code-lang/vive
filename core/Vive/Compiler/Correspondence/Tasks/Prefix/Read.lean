-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Route

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

private def proof (row : Homes) (arg : Arg) : Result {term // operand row arg = some term} :=
  match operand row arg with
  | some v => .ok ⟨v,rfl⟩
  | none => .error "expected a captured input word"

private structure Assigned (row : Homes) (op : Op) where
  slot : Nat
  value : Term
  writes : Write row op slot value

private def assign (row : Homes) : (op : Op) → Result (Assigned row op)
  | .set dst src => do
    let x ← proof row src
    return ⟨dst,x.val,.set x.property⟩
  | .len dst src =>
    if h : row[src]?.join = some .bytes then .ok ⟨dst,.extent,.length h⟩
    else .error "expected the original byte root"
  | .bin .sub dst a b => do
    let x ← proof row a
    let y ← proof row b
    return ⟨dst,.sub x.val y.val,.sub x.property y.property⟩
  | _ => .error "unsupported computation before task dispatch"

private def follow [DecidableEq Instr] (proc : CheckedProc) (pc : Nat) (row : Homes) :
    Nat → Result (Reached proc pc row)
  | 0 => .error "no task invocation in the preflight"
  | n+1 => match hit : proc.code[pc]? with
    | some (.step (.call name [] args []) y z) =>
      .ok ⟨⟨name,args,y,z,pc,row⟩,[],.call hit⟩
    | some (.step (.cmp .le a b) y z) => do
      let x ← proof row a
      let b ← proof row b
      if reject : proc.code[z]? = some (.ret false) then
        let tail ← follow proc y row n
        return ⟨tail.exit,⟨x.val,b.val⟩ :: tail.tests,.check hit reject x.property b.property tail.route⟩
      throw "task guard does not refuse directly"
    | some (.step op y _) => do
      let slot ← assign row op
      let tail ← follow proc y (row.set! slot.slot (some (.value slot.value))) n
      return ⟨tail.exit,tail.tests,.set hit slot.writes tail.route⟩
    | _ => .error "expected captures or a task dispatch"

def examine [DecidableEq Instr] (proc : CheckedProc) (inputs root : Nat) :
    Result (Reached proc 0 (initial proc inputs root)) :=
  follow proc 0 (initial proc inputs root) proc.code.size

end Vive.Compiler.Correspondence.Tasks.Prefix
