-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Core.ByteLiterals.Decode

/-! Source expansion for a table with a companion offset table.
    Each payload row contributes one cumulative endpoint, located
    at that row. The initial zero belongs to the header. -/
namespace Vive.Source.TableOffsets

def arguments (d : Declaration) : List String :=
  match d.header.words with
  | "private" :: rest => rest
  | rest => rest

def advance (width location : String) (count : Nat) (item : String) : Except String Nat := do
  if width == "u8" && Core.ByteLiterals.quoted item then
    let bytes ← (Core.ByteLiterals.decode item).mapError fun msg => s!"{location}: {msg}"
    return count + bytes.size
  return count + 1

def point (row : Line) (count : Nat) : Line := {row with content := [toString count]}

def append (width : String) (state : Nat × Array Line) (row : Line) : Except String (Nat × Array Line) := do
  let count ← row.words.foldlM (advance width row.location) state.1
  return (count,state.2.push (point row count))

def build (width : String) (d : Declaration) : Except String (Array Line) := do
  let (_,endpoints) ← d.body.foldlM (append width) (0,#[point d.header 0])
  return endpoints

end Vive.Source.TableOffsets
