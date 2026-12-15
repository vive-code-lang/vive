-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Writes
import Vive.Analysis.Reachable

/-! Private C word loans capture an automatic object. A label walk
    from each address assignment checks that the captured home stays
    unmodified up to return, including by addressed call operands. -/
namespace Vive.C.Views.Loans
open Analysis.Reachable

def addressed (vars : Vars) (home : Nat) : Call.Operand → Bool
  | .actual arg => arg.pointer && index? vars arg.place == some home
  | _ => false

def touched (vars : Vars) (b : Block) (home : Nat) :=
  match b with
  | .compound t => (t.writes vars).contains home
  | .calculation d => d.touched vars home
  | .product t => scalar? vars t.high == some home || scalar? vars t.low == some home
  | .call site => site.args.any (addressed vars home)
  | .window w .. => view? vars w.dst == some home
  | .borrow dst .. => loan? vars dst == some home
  | _ => b.output.bind (scalar? vars) == some home

def targets (w : Worker) (l : String) : Except String (List String) :=
  .ok (((w.fetch l).map Block.targets).getD [])

def stable (w : Worker) (home : Nat) (start : String) :=
  match reachableFromRoots [start] (targets w) with
  | .ok labels => labels.all fun l => !(w.fetch l).any (touched w.vars · home)
  | .error _ => false

def anchored (w : Worker) : Block → Bool
  | .borrow dst src label =>
    match loan? w.vars dst,word? w.vars src with
    | some i,some home => w.params.length ≤ i && w.params.length ≤ home && i != home && stable w home label
    | _,_ => false
  | _ => true

def mentions (v : Variable) (defs : List String) :=
  if v.mode.kind == .loan then
    v.alias.any (fun name => defs.contains ("typedef const uint64_t *" ++ name ++ ";"))
  else true

def declared (defs : List String) (w : Worker) := w.vars.all (mentions · defs)

end Vive.C.Views.Loans
