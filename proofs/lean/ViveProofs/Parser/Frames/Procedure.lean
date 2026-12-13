-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Formals
import ViveProofs.Parser.Frames.Braces
import ViveProofs.CoreSyntax.Header.Frame

/-! The formals and both exit clauses assemble the physical frame. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor Token Parse)
open Vive.Source (Signature)
open CoreSyntax.Header (signature_iff)
open Operands (procedure_name_iff arguments_iff)

def clause (fields : List String) := if fields.isEmpty then ["-"] else fields

open Vive.Surface.Frame.TypeNames (expandNotation mapSlot) in
def signatureWords (args : List (Vive.Source.SlotMode × String)) (success negative : List String) :=
  let inputs := args.flatMap fun (mode,slot) => mode.words slot
  let entry := if args.any (·.1.explicitAccess) then "(" :: inputs ++ [")"] else ["in"] ++ clause inputs
  (entry ++ ["ok"] ++ clause success ++ ["err"] ++ clause negative).map (mapSlot expandNotation)

theorem lift_iff (m : Except String α) : Reads (liftM m : Parse α) s val t ↔ m = .ok val ∧ s = t := by
  cases m with
  | error e =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | ok a =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,e⟩; cases h; cases e; rfl

end ViveProofs.Parser.Frames
