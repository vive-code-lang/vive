-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.C

/-- Keep jumps and target alternatives until all labels in this C function
    are known. Plain statement text carries no control-flow edges. -/
inductive Statement where
  | text (code : String)
  | jump (name : String)
  | mark (name : String)
  | append (left right : Statement)
  | located (directive : String) (body : Statement)
  | whenTarget (test : String) (yes : Statement)
  | target (test : String) (yes no : Statement)
  deriving BEq

namespace Statement

instance : Coe String Statement := ⟨text⟩
instance : Append Statement := ⟨append⟩
instance : HAppend String Statement Statement := ⟨fun s r => append (text s) r⟩
instance : HAppend Statement String Statement := ⟨fun l s => append l (text s)⟩

def mapJumps (rename : String → String) : Statement → Statement
  | .jump name => .jump (rename name)
  | .located loc body => .located loc (mapJumps rename body)
  | .append l r => .append (mapJumps rename l) (mapJumps rename r)
  | .whenTarget test y => .whenTarget test (mapJumps rename y)
  | .target test y n => .target test (mapJumps rename y) (mapJumps rename n)
  | s => s

def retarget (old newName : String) := mapJumps fun name => if name == old then newName else name

def join (sep : String) : List Statement → Statement
  | [] => text ""
  | x :: xs => xs.foldl (fun p q => p ++ sep ++ q) x

end Statement

def label (pc : Nat) := "L" ++ toString pc

def go (pc : Nat) := Statement.jump (label pc)

/-- Evaluate the condition even if both edges reach the same block. -/
def branch (condition : String) (yes no : Nat) : Statement :=
  "if (" ++ condition ++ ") " ++ go yes ++ " " ++ go no

def mark (pc : Nat) := Statement.mark (label pc)

end Vive.C
