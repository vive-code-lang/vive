-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Core.IR.Declarations

namespace Vive.Source

structure ForeignBinding where
  procedure : Procedure
  symbol : String
  mode : Core.ForeignMode

/-- Bind the C symbol to the procedure frame used by ordinary callers. -/
def Declaration.foreignBinding (d : Declaration) : Except String ForeignBinding := do
  let (mode, words) ← match d.words with
    | "foreign" :: "trusted" :: "threadsafe" :: "nounwind" :: "noescape" :: ws => pure (Core.ForeignMode.threadSafeNoescape, ws)
    | "foreign" :: "trusted" :: "threadsafe" :: "nounwind" :: ws => pure (.threadSafe, ws)
    | "foreign" :: "trusted" :: "transfer" :: "nounwind" :: ws => pure (.transport, ws)
    | "foreign" :: "trusted" :: "nounwind" :: "noescape" :: ws => pure (.noescape, ws)
    | "foreign" :: "trusted" :: "nounwind" :: ws => pure (.localCall, ws)
    | _ => d.header.problem "expected a trusted nounwind foreign contract"
  let "proc" :: name :: "c" :: symbol :: sig := words |
    d.header.problem "expected proc NAME c SYMBOL followed by a frame signature"
  let procedure ← match d.procedure with
    | some p => pure p
    | none => do
      let frame ← (Signature.parse sig).mapError fun msg => s!"{d.header.location}: {name}: {msg}"
      pure ⟨name,frame,false⟩
  return ⟨procedure,symbol,mode⟩

/-- The header index and body loader parse the same physical declaration. -/
def Declaration.parseProcedure (d : Declaration) : Except String Procedure := do
  match d.words with
  | "foreign" :: _ => return (← d.foreignBinding).procedure
  | "proc" :: name :: raw | "method" :: name :: raw | "asm" :: "proc" :: name :: raw =>
    let cold := raw.head? == some "cold"
    let signature := if cold then raw.drop 1 else raw
    let frame ← (Signature.parse signature).mapError fun e => s!"{d.header.location}: {name}: {e}"
    return ⟨name, frame, cold⟩
  | _ => d.header.problem "expected a procedure declaration"

def Declaration.procedure? (d : Declaration) : Except String (Option Procedure) := do
  if let some p := d.procedure then return some p
  if d.words.head?.any (["proc","foreign","method","asm"].contains ·) then
    return some (← d.parseProcedure)
  return none

/-- Procedure modifiers precede the proc keyword. Renaming a foreign
    procedure changes its Vive name and preserves its provider symbol. -/
def Declaration.renameProcedure (d : Declaration) (name : String) : Declaration :=
  let words := d.header.words.set (d.header.words.idxOf "proc" + 1) name
  {d with header := {d.header with content := .text words}, procedure := d.procedure.map fun p => {p with name}}

def Declaration.frameWords (d : Declaration) : List String :=
  match d.header.words.drop (d.header.words.idxOf "proc" + 2) with
  | "c" :: _ :: frame => frame
  | frame => frame

end Vive.Source
