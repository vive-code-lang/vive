-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Braced
import Vive.Source.HeaderKinds

/-! Prepasses inspecting declaration and import rows retain physical
    coordinates. A row beginning inside a multiline Surface comment
    is invisible to these passes, even at column zero. -/
namespace Vive.Source

namespace Comments

inductive Region where
  | core
  | logical
  | braced (last : Nat)

def enter (row : Rows.Row) : Region :=
  if Bodies.logicalHead row.slice || Surface.Frame.Interface.starts row.slice then .logical
  else if Braced.starts row.slice then
    match Braced.ending row "" true with
    | .ok (some (last,_)) => .braced last.number
    | _ => .core
  else .core

def Region.inside (row : Rows.Row) : Region → Bool
  | .core => false
  | .braced last => row.number < last
  | .logical => !Rows.topLevel row.slice

structure State where
  region : Region := .core
  remaining : Nat := 0
  hidden : Std.HashSet Nat := {}

def step (s : State) (r : Rows.Row) : State :=
  if s.remaining > 0 then
    {s with remaining := s.remaining-1, hidden := s.hidden.insert r.number}
  else if s.region.inside r then
    {s with remaining := Surface.Lexer.continued r.slice}
  else {s with region := enter r}

/-- One-based line numbers that begin inside a multiline comment
    within a logical or braced Surface body. -/
def hidden (source : String) : Std.HashSet Nat :=
  if Surface.Lexer.mayOpenBlock source 0 source.utf8ByteSize then ((Rows.all source).foldl step {}).hidden
  else {}

end Comments
end Vive.Source
