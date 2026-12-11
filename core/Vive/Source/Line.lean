-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Instruction

namespace Vive.Source

structure Line where
  number : Nat
  content : Vive.Source.Instruction
  file : Option String := none
  column : Nat := 1
  deriving Inhabited, Repr

def Line.words (ln : Line) := ln.content.words

def Line.location (ln : Line) := (ln.file.map (· ++ ": ") |>.getD "") ++ s!"line {ln.number}"

def Line.problem (ln : Line) (message : String) : Except String α :=
  .error s!"{ln.location}: {message}"

/-- Labels name the following instruction, including an instruction written
    on the same line. PC assignment happens after the owning lowering expands it. -/
def statement (words : List String) : Option String × List String :=
  match words with
  | head :: tail => if head.endsWith ":" then (some (head.dropRight 1),tail) else (none,words)
  | [] => (none,[])

end Vive.Source
