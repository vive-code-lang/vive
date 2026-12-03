-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Verification

/-! Relate a lexical invocation to the public values of the selected graph.
    Native replies may use the supplied host state. The statement covers
    success and refusal with their resulting memory and host state. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference Lexical.Owned
open FrameOccupancy.Composition (Inputs)

structure Translation (source : Result Meaning) (compiled : Result Checked) (name target : String) where
  meaning : Meaning
  read : source = .ok meaning
  input : Checked
  built : compiled = .ok input
  graph : Checked
  names : Selection.Names
  selected : input.prepareRoots target = .ok (graph,names)
  verified : Verified meaning graph name target

def check (source : Result Meaning) (compiled : Result Checked) (name target : String) :
    Result (Translation source compiled name target) := do
  match source,compiled with
  | .error why,_ | _,.error why => throw why
  | .ok front,.ok input =>
    match s : input.prepareRoots target with
    | .error why => throw why
    | .ok (graph,names) =>
      return ⟨front,rfl,input,rfl,graph,names,s,← verify front graph names name target⟩

def CompiledEmits (source : Result Exact.Program) (compiled : Result Checked) (name target : String)
    (policy : RunPolicy) (oracle : Provider.Oracle σ) (args : Slots) (m : Memory) (x : σ)
    (ok : Bool) (out : Slots) (after_ : Memory) (y : σ) :=
  ∃ p input g names q, source = .ok p ∧ compiled = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some q ∧ Exact.Emits p name g policy oracle q args m x ok out after_ y

def Translation.accepts (c : Translation source compiled name target) (args : Slots) (oracle : Provider.Oracle σ) :=
  Inputs c.graph.records c.verified.worker.decl args ∧ Provider.Supplies c.graph oracle (Typed.Reply c.graph.records)

abbrev Certificate (t : Text) (compiled : Result Checked) (name target : String) := Translation (t.read name) compiled name target

theorem Certificate.emits_iff (c : Certificate t input name target) (valid : c.accepts args oracle) :
    t.produces policy oracle name args mem host ok values final last ↔
      CompiledEmits t.program input name target policy oracle args mem host ok values final last := by
  have declaration := Text.authored c.read
  have found := c.verified.selected
  simp at found
  simp [Text.produces,c.read,CompiledEmits,declaration,c.built,c.selected,found]
  exact c.verified.emits_iff valid.1 valid.2

/-- Two validated deployments derived from identical textual input yield
    the same public values under any admitted invocation and supplier. -/
theorem Certificate.same (a : Certificate left input name target) (b : Certificate right other name dest)
    (equal : left = right) (original : a.accepts args oracle) (second : b.accepts args oracle) :
    CompiledEmits left.program input name target policy oracle args m x ok out after_ y ↔
      CompiledEmits right.program other name dest policy oracle args m x ok out after_ y := by
  rw [←a.emits_iff original,←b.emits_iff second,equal]

end ViveProofs.Expressions.Resources
