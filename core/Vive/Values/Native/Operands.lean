import Vive.C.Word
import Vive.Values.Native.Emitter
import Vive.C.Statement

/-! Spell procedure names, operands and jump targets in generated C workers. -/
open Vive.C (Statement)

namespace Vive.Values.Native

def procName (namePrefix : String) (names : List String) (name : String) := namePrefix ++ "p_" ++ toString (names.idxOf name)

def lookupProc (p : Checked) (name : String) : Result CheckedProc := do
  let some proc := p.procs.find? (·.decl.name == name) | throw ("unknown value procedure: " ++ name)
  return proc

def Emitter.typeAt (e : Emitter) (i : Nat) : Result Ty := do
  let some s := e.proc.decl.slots[i]? | throw s!"invalid native value slot {i}"
  return s.ty

def Emitter.place (e : Emitter) (i : Nat) : String :=
  let i := (e.sharedInputs.lookup i).getD i
  if e.valueInputs.contains i then "a" ++ toString i
  else if i < e.argumentCount then "(*a" ++ toString i ++ ")"
  else if let some (root, field) := e.recordFields.findSome? (fun p => (p.field? i).map (p.root, ·)) then
    "((*a" ++ toString root ++ ").f" ++ toString field ++ ")"
  else "s" ++ toString i

def Emitter.bank (_ : Emitter) (i : Nat) : String := s!"banks[{i}]"

def Emitter.bankActuals (e : Emitter) (target : String) (args : List Nat) : List String :=
  if !e.frames.banked target then [] else
    match args with
    | [] => ["NULL"]
    | first :: _ =>
      if args == List.range' first args.length then [if first == 0 then "banks" else s!"(banks + {first})"]
      else ["(struct vive_row *[]){" ++ String.intercalate ", " (args.map e.bank) ++ "}"]

def Emitter.arg (e : Emitter) : Arg → String :=
  C.word fun i => if e.lowWords.contains i then "((uint64_t)" ++ e.place i ++ ")" else e.place i

namespace Instructions
export C (label go)
end Instructions

end Vive.Values.Native
