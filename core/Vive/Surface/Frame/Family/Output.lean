-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.Arithmetic

/-! Emission of static copies and named instances. Loop bodies
    inherit the surrounding mode. Named instances use the mode in
    effect at their definition. -/
namespace Vive.Surface.Frame.FamilyOutput
open Source (ArithmeticMode)

structure Buffer where
  rows : Array ExpandedRow := #[]
  arithmetic : ArithmeticMode := .checked

def Buffer.add (s : Buffer) (r : ExpandedRow) : Buffer :=
  ⟨s.rows.push r,(arithmeticMode? r.text.toSubstring).getD s.arithmetic⟩

def marker (line : Nat) (mode : ArithmeticMode) : ExpandedRow :=
  ⟨arithmeticLine mode,{number:=line,scopeMarker:=true}⟩

def Buffer.selectMode (s : Buffer) (line : Nat) (mode : ArithmeticMode) : Buffer :=
  if s.arithmetic == mode then s else ⟨s.rows.push (marker line mode), mode⟩

@[specialize] def copy (render : Nat → Except String ExpandedRow) (i : Nat) : Nat → Buffer → Except String Buffer
  | 0, s => .ok s
  | remaining+1, s => do copy render (i+1) remaining (s.add (← render i))

def named (u : DeclarationFamily.Use) (line : Nat) (s : Buffer) : Except String Buffer := do
  let initial := s.selectMode line u.family.arithmetic
  let rows ← copy (fun j => u.family.expandRow j u.bindings "" u.keys u.privateRoots (some line)) 0 u.family.body.size initial
  return rows.selectMode line s.arithmetic

def selected (path : String) (b : StaticBlock) (s : Buffer) :=
  b.family.rows.foldlM (init:=s) fun out vs =>
    let env := Substitution.environment b.family.names vs
    copy (fun j => b.body.expandRow path j env) 0 b.body.rows.size out

end Vive.Surface.Frame.FamilyOutput
