-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.CallSummary

namespace Vive.Core

private def entryWord (arity : Nat) : Arg → Bool
  | .lit _ => true
  | .reg i => i < arity

/-- The frontend may initialize scratch words before the first branch.
    Ignore those writes only if the branch reads literals or original inputs. -/
def EarlySuccess.find? (code : Array Instr) (arity pc : Nat) : Option EarlySuccess :=
  if h : pc < code.size then
    match code[pc] with
    | .step (.set i _) next _ =>
      if i >= arity && next == pc + 1 then EarlySuccess.find? code arity (pc + 1) else none
    | .step (.cmp op x y) yes no =>
      let hit := code[yes]? matches some (.ret true)
      if entryWord arity x && entryWord arity y && (hit || (code[no]? matches some (.ret true))) then
        some ⟨op,x,y,hit⟩ else none
    | _ => none
  else none
termination_by code.size - pc

def EarlySuccess.ofProc? (p : CheckedProc) : Option EarlySuccess := do
  guard (p.decl.nativeLeaf.isNone && p.decl.args.all fun s =>
    s.live && s.ty == .word && s.methodMode == .input)
  EarlySuccess.find? p.code p.decl.args.length 0

end Vive.Core
