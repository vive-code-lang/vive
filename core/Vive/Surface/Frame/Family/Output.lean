-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Family.Render
import Vive.Source.LocalNames

/-! Emission of static copies and named instances. Loop bodies
    inherit the surrounding mode. Named instances use the mode in
    effect at their definition. -/
namespace Vive.Surface.Frame.FamilyOutput

abbrev Buffer := Array ExpandedRow

def beginFamily (line : Nat) (f : DeclarationFamily) : ExpandedRow :=
  ⟨"namespace",{number := line, boundary := .family f.arithmetic f.definitionId f.roles}⟩

def enter (number : Nat) : ExpandedRow := ⟨"namespace",{number}⟩

def dedent (number : Nat) : ExpandedRow :=
  ⟨Source.Bodies.namespaceEnd,{number,boundary:=.dedent}⟩

@[specialize] def copy (render : Nat → Except String ExpandedRow) (i : Nat) : Nat → Buffer → Except String Buffer
  | 0, s => .ok s
  | remaining+1, s => do copy render (i+1) remaining (s.push (← render i))

def named (u : DeclarationFamily.Use) (line : Nat) (s : Buffer) : Except String Buffer := do
  let initial := s.push (beginFamily line u.family)
  let rows ← copy (fun j => u.family.expandRow j u.bindings "" u.keys u.privateRoots (some line)) 0 u.family.body.size initial
  return rows.push (dedent line)

def selected (path : String) (b : StaticBlock) (s : Buffer) :=
  let number := b.body.first+1
  b.family.rows.foldlM (init:=s) fun out vs => do
    let env := Substitution.environment b.family.names vs
    let rows ← copy (fun j => b.body.expandRow path j env) 0 b.body.rows.size (out.push (enter number))
    return rows.push (dedent number)

end Vive.Surface.Frame.FamilyOutput
