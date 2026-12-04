-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Selection

/-! An unlowered key operation denotes a call to the Vive structural key
    library, specialized at the type of the operand in the admitted frame.
    Recheck that library in isolation, without any candidate worker. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

deriving instance DecidableEq for Keys.Kind
local instance : BEq Keys.Kind := instBEqOfDecidableEq

abbrev Requests := List (Keys.Kind × Ty)

def recipes (records : List Record) (entry : String) (rs : Requests) : Result Checked := do
  if rs.isEmpty then return {records, procs := []}
  let defs ← Keys.generate records rs (KeyLower.keySymbol entry rs) (KeyLower.helperSymbol entry)
  Core.check {records,procs := defs}

theorem recipes_checked (h : recipes records entry rs = .ok lib) (hit : lib.findProc? n = some q) :
    ∃ defs, Keys.generate records rs (KeyLower.keySymbol entry rs) (KeyLower.helperSymbol entry) = .ok defs ∧
      Core.check {records,procs := defs} = .ok lib := by
  unfold recipes at h
  split at h
  · cases Except.ok.inj h
    rw [Checked.findProc?_eq] at hit
    cases hit
  · exact Result.bind_ok h

structure Recipe where
  entry : String
  requests : Requests
  library : Checked

def Recipe.name (k : Recipe) := KeyLower.keySymbol k.entry k.requests

/-- An ordinary instruction, optionally preceded by ordered assignments.
    Aliasing hash operands need a fresh slot before the accumulator is reset. -/
structure Action where
  pre : List Op
  last : Instr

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
    if a == b then .immediate (.jump y) else .worker .equal (typeOf a) [] [a,b] y z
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

private def successor (code : Array Instr) (pc : Nat) :=
  match code[pc]? with | some (.step _ y _) => y | _ => pc

/-- PC numbers for additional assignments are immaterial. Their operands
    and order, and the final instruction including both edges, must match. -/
def Sequence (code : Array Instr) (pc : Nat) (last : Instr) : List Op → Prop
  | [] => code[pc]? = some last
  | op::ops =>
    let dst := successor code pc
    code[pc]? = some (.step op dst dst) ∧ Sequence code dst last ops

private def checkSequence (code : Array Instr) (pc : Nat) (last : Instr) :
    (ops : List Op) → Decidable (Sequence code pc last ops)
  | [] => inferInstanceAs (Decidable (code[pc]? = some last))
  | op::ops =>
    let dst := successor code pc
    letI := checkSequence code dst last ops
    inferInstanceAs (Decidable (code[pc]? = some (.step op dst dst) ∧ Sequence code dst last ops))

instance : Decidable (Sequence code pc last ops) := checkSequence code pc last ops

theorem Sequence.cons (s : Sequence code pc last (op::ops)) :
    ∃ dst, code[pc]? = some (.step op dst dst) ∧ Sequence code dst last ops := ⟨_,s⟩

/-- Keep the original entry PCs. A prelude's continuation and the final
    key call inherit the same source PC as the first assignment. -/
def layout (steps : Array Action) : Array (Nat × Instr) := Id.run do
  let mut entries := #[]
  let mut extras := #[]
  for x in steps do
    let pc := entries.size
    match x.pre with
    | [] => entries := entries.push (pc,x.last)
    | op::tail =>
      let at_ := steps.size + extras.size
      entries := entries.push (pc,.step op at_ at_)
      for act in tail do
        let after := steps.size + extras.size + 1
        extras := extras.push (pc,.step act after after)
      extras := extras.push (pc,x.last)
  return entries ++ extras

def assemble (steps : Array Action) : Array Instr := (layout steps).map Prod.snd

end Vive.Compiler.Correspondence.Selection
