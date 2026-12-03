-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Preflight
import Vive.Compiler.ValueABI.Results.Substitution

/-!
# Contracts for value calls

A helper takes its inputs and fresh results in the declared order.
Its contract says that, given an encoding of its input shape, every
successful execution returns an encoding of its result shape. Hints
guide the reader. The proof checks the concrete callee, its slot
layout and every caller's supplied words.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine

theorem Encoded.atWord (ok : Encoded shape slots base) (inside : i < shape.width) :
    slots[base+i]? = some (some (.word (payload slots base i))) := by
  obtain ⟨_,xs,enc,cell⟩ := ok
  have hit := cell i _ (getElem?_pos xs i (by rw [enc.size]; exact inside))
  rw [payload_cell hit,hit]

theorem Encoded.pass (ok : Encoded shape slots base) (good : shape.valid) :
    (shape.plan 0).run (payload slots base) := by
  rw [shape.plan_iff good]
  obtain ⟨_,xs,enc,cell⟩ := ok
  apply (enc.interpret good ?_).1
  apply List.ext_getElem (by simp [enc.size])
  intro i _ inside
  have hit := cell i _ (getElem?_pos xs i inside)
  simpa [window] using payload_cell hit

theorem Encoded.entry (input : Encoded shape args 0) (size : args.size = q.decl.args.length)
    (width : shape.width ≤ args.size) :
    Knows (payload args 0) (initial q.decl shape.width).homes (entrySlots q args) := by
  refine ⟨by simp [initial,entrySlots,size,Proc.slots],?_⟩
  intro i a found
  by_cases bound : i < q.decl.slots.length <;> simp [initial,Array.getElem?_ofFn,bound] at found
  obtain ⟨inside,rfl⟩ := found
  have h := input.atWord inside
  simpa [entrySlots,Array.getElem?_append_left (show i < args.size by omega),Atom.get] using h

structure Schema where
  inputs : Shape
  output : Shape
  parameters : inputs.valid
  result : output.valid

def Schema.ofSignature (s : Signature env fn) : Schema :=
  ⟨s.inputs,s.output,s.parameters.valid,s.result.valid⟩

def Schema.ofType (env : Vive.Surface.TypeEnv) (fn : Vive.Surface.FunctionType) : Result Schema := do
  let ⟨args,ins⟩ ← parameterShape env fn.params
  let ⟨shape,out⟩ ← reader env fn.result
  return ⟨args,shape,ins.valid,out.valid⟩

def Promises (g : Checked) (q : CheckedProc) (shape : Schema) :=
  ∀ {args}, args.size = shape.inputs.width+shape.output.width → Encoded shape.inputs args 0 →
    ∀ {policy mem fuel final slots},
      exec g policy fuel (frame q args) [] mem = .ok (.returned true slots,final) →
        Encoded shape.output slots shape.inputs.width

structure Contract (g : Checked) where
  name : String
  proc : CheckedProc
  resolved : g.findProc? name = some proc
  layout : Schema
  holds : Promises g proc layout

abbrev Contracts (g : Checked) := Std.HashMap String (Verdict (Contract g))
abbrev Hints := String → Result Schema

end Vive.Compiler.ValueABI.Results
