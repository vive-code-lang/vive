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

structure Landing (q : CheckedProc) (from_ : Nat) (src : Homes) where
  pc : Nat
  row : Homes
  tests : List Test
  instruction : Instr
  walk : Walk q pc row instruction from_ src tests

def follow [DecidableEq Instr] (proc : CheckedProc) (pc : Nat) (row : Homes) :
    Nat → Result (Landing proc pc row)
  | 0 => .error "no task invocation in the preflight"
  | n+1 => match hit : proc.code[pc]? with
    | some (.step (.call ..) ..) | some (.step .joinStart ..) =>
      .ok ⟨pc,row,[],_,.arrived hit⟩
    | some (.step (.cmp .le a b) y z) => do
      let x ← proof row a
      let b ← proof row b
      if reject : proc.code[z]? = some (.ret false) then
        let tail ← follow proc y row n
        return ⟨tail.pc,tail.row,⟨x.val,b.val⟩ :: tail.tests,tail.instruction,.check hit reject x.property b.property tail.walk⟩
      throw "task guard does not refuse directly"
    | some (.step op y _) => do
      let slot ← assign row op
      let tail ← follow proc y (row.set! slot.slot (some (.value slot.value))) n
      return ⟨tail.pc,tail.row,tail.tests,tail.instruction,.set hit slot.writes tail.walk⟩
    | _ => .error "expected captures or a task dispatch"

def examine [DecidableEq Instr] (proc : CheckedProc) (inputs root : Nat) :
    Result (Reached proc 0 (initial proc inputs root)) := do
  let ⟨pc,row,tests,.step (.call name [] args []) y n,walk⟩ ← follow proc 0 (initial proc inputs root) proc.code.size
    | throw "expected the window helper call"
  return ⟨⟨name,args,y,n,pc,row⟩,tests,walk⟩

end Vive.Compiler.Correspondence.Tasks.Prefix
