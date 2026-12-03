-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Program
import ViveProofs.Renderer.Statement

/-! The emitted C statement fragment for inline and packed accesses.
    The four supplied operand spellings fill the expression positions. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open ByteIO (Form)

def jump (label : Nat) := "goto " ++ ("L" ++ toString label) ++ ";"

def transfer (a : Names) (form : Form) :=
  match form with
  | .load => a.dst ++ " = " ++ a.view ++ ".data[" ++ a.pos ++ "];"
  | .store => a.view ++ ".data[" ++ a.pos ++ "] = (uint8_t)" ++ a.value ++ ";"

def direct (a : Names) (form : Form) (checks : List Test) (yes no : Nat) :=
  let done := transfer a form ++ " " ++ jump yes
  match checks with
  | [] => done
  | _ => "if (!(" ++ String.intercalate " && " (checks.map (Test.code a)) ++ ")) " ++ jump no ++ " " ++ done

def pointer (view : String) (octets : Bool) (displacement : Nat) :=
  let base := if octets then "((const uint8_t *)" ++ view ++ ".data + offset)" else view ++ ".data + offset"
  if displacement == 0 then base else "(" ++ base ++ ") + " ++ toString displacement

def guardLines (a : Names) (refused : List Test) (no : Nat) :=
  if refused.isEmpty then [] else ["  if (" ++ String.intercalate " || " (refused.map (Test.code a)) ++ ") " ++ jump no]

def entry (a : Names) (form : Form) (refused : List Test) (no : Nat) :=
  let value := match form with
    | .load => []
    | .store => ["  const uint64_t value = " ++ a.value ++ ";"]
  ["{","  const uint64_t offset = " ++ a.pos ++ ";"] ++ value ++ guardLines a refused no

def shifted (bits : Nat) := if bits == 0 then "value" else "(value << " ++ toString bits ++ ")"

def exit (a : Names) (form : Form) (bits yes : Nat) :=
  let line := match form with
    | .load => "  " ++ a.dst ++ " = " ++ shifted bits ++ "; "
    | .store => "  "
  [line ++ jump yes,"}"]

/-- A derivation preserves the entire conditional, transfer, and both
    control-flow destinations in the emitted syntax. The packed body
    must parse through the independent unsigned element reader. -/
def Source (a : Names) (form : Form) (octets : Bool) (yes no : Nat) (text : String) : Block → Prop
  | .reject => text = jump no
  | .inlineByte tests => text = direct a form tests yes no
  | .packed refused disp bits element =>
    ∃ lines, ByteIO.parseElement form (pointer a.view octets disp) lines = some element ∧
      text = String.intercalate "\n" (entry a form refused no ++ lines ++ exit a form bits yes)

end ViveProofs.Renderer.ByteAccess
