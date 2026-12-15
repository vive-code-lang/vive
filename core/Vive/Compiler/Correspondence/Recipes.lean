-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Symbols
import Vive.Compiler.Correspondence.Selection.Instruction
import Vive.Compiler.Correspondence.Selection.Layout

/-! An unlowered key operation denotes a call to the Vive structural key
    library, specialized at the type of the operand in the admitted frame.
    The interpretation supplies the independently checked library. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

deriving instance DecidableEq for Keys.Kind
local instance : BEq Keys.Kind := instBEqOfDecidableEq

abbrev Requests := List (Keys.Kind × Ty)

structure Recipe where
  entry : String
  requests : Requests
  library : Checked

def Recipe.name (k : Recipe) := KeyLower.keySymbol k.entry

def Recipe.invoke (k : Recipe) (kind : Keys.Kind) (ty : Ty) (pre : List Op)
    (args : List Nat) (yes no : Nat) : Option Action :=
  if (kind,ty) ∈ k.requests ∧ (k.library.findProc? (k.name kind ty)).isSome then
    some ⟨pre,.step (.call (k.name kind ty) [] args []) yes no⟩
  else none

theorem Recipe.invoked {k : Recipe} (h : k.invoke kind ty pre args y z = some action) :
    (kind,ty) ∈ k.requests ∧ (k.library.findProc? (k.name kind ty)).isSome ∧
    action = ⟨pre,.step (.call (k.name kind ty) [] args []) y z⟩ := by
  unfold Recipe.invoke at h
  split at h
  · rename_i checked
    exact ⟨checked.1,checked.2,Option.some.inj h.symm⟩
  · contradiction

def snapshot : Instr → Bool
  | .step (.hash d s) .. => d == s
  | _ => false

inductive Plan where
  | ordinary
  | invalid
  | immediate (op : Instr)
  | worker (kind : Keys.Kind) (ty : Ty) (assign : List Op) (args : List Nat) (yes no : Nat)

/-- Interpret an instruction in its instantiated frame. The decision
    uses the source operands, independently of the rechecked lines. -/
def plan (i : ProcInstance) (raw : Package.Body) (pc : Nat) (ins : Instr) : Plan :=
  let typeOf := fun s => (Check.slotAt raw.decl s).ty.subst (raw.decl.params.zip i.types)
  let set := fun d v => Op.set d (.lit v)
  match ins with
  | .step (.hashRef d s) y z =>
    match typeOf s with
    | .ref t => .worker .hashRef t [set d 0] [s,d] y z
    | _ => .invalid
  | .step (.hash d s) y z =>
    if d == s then
      let temp := raw.decl.slots.length + ((raw.code.extract 0 pc).filter snapshot).size
      .worker .hash (typeOf s) [.set temp (.reg s),set d 0] [temp,d] y z
    else .worker .hash (typeOf s) [set d 0] [s,d] y z
  | .step (.equal a b) y z =>
    if a == b then .immediate (.jump y)
    else if typeOf a == .word then .immediate (.step (.cmp .eq (.reg a) (.reg b)) y z)
    else .worker .equal (typeOf a) [] [a,b] y z
  | .step (.compareKeys d a b) y z =>
    if typeOf a == .word then .immediate (.step (.bin .order d (.reg a) (.reg b)) y y)
    else if a == b then .immediate (.step (set d 1) y y)
    else .worker .compare (typeOf a) [set d 1] [a,b,d] y z
  | .step (.relateRefs relation d a b) y z =>
    match typeOf a with
    | .ref t => if a == b then .immediate (.step (set d 1) y y)
      else .worker (.ofRef relation) t [set d 1] [a,b,d] y z
    | _ => .invalid
  | _ => .ordinary

def action (k : Recipe) (src : Inputs) (linked : Checked) (named : Names)
    (i : ProcInstance) (raw : Package.Body) (pc : Nat) (ins : Instr) : Option Action :=
  match plan i raw pc ins with
  | .ordinary => (instruction src linked named raw.decl (raw.decl.params.zip i.types) pc ins).map (Action.mk [])
  | .invalid => none
  | .immediate done => some ⟨[],done⟩
  | .worker kind ty pre args y z => k.invoke kind ty pre args y z

end Vive.Compiler.Correspondence.Selection
