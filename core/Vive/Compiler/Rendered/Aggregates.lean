-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import Vive.Core.Native.MappedC.Bodies.Providers

/-! Check a generated worker group that transfers flat word products
through ordinary calls and word stages through external adapters. -/
namespace Vive.Compiler.Rendered.Aggregates
open Core Native
open MappedC.Bodies.Providers (Image)
open ScalarC.Hosted (catalog Covers)
variable {src low : Checked} {name sym : String} {u : C.TranslationUnit} {ds : Option (List String)}

abbrev Chain (src low : Checked) (name sym : String) (u : C.TranslationUnit) (ds : Option (List String)) :=
  Rendered.Chain src low name sym u (fun p _ => Image (catalog src) p name sym u ds) .byValue

private def compact (w : MappedC.Bodies.Context) :=
  let write := Literals.assignments w.proc (fun i => w.worker.fetch (C.label i) matches some (.assign ..))
  let branch := Decisions.edges (write.getD w.proc) w.labels
    (fun i dst => decide (w.worker.fetch (C.label i) = some (.jump (C.label dst))))
  branch <|> write

/-- Read folded comparisons in helpers reached through struct arguments.
The optimizer must validate every proposed change against the original. -/
def proposal (p : Checked) (name sym : String) (u : C.TranslationUnit) :=
  let inv := MappedC.Bodies.unitInventory p u
  let changed := (inv.keys (name,sym)).filterMap (fun k => (inv.lookup k).bind compact)
  Decisions.substitute p changed

inductive Certificate (src low : Checked) (name sym : String) (u : C.TranslationUnit) (ds : Option (List String)) where
  | direct (image : Image (catalog src) src name sym u ds)
  | optimized (covered : Covers (catalog src) src) (origin : g = low ∨ proposal low name sym u = some g)
      (chain : Chain src g name sym u ds)

namespace Certificate
def isDirect : Certificate src low name sym u ds → Bool
  | .direct .. => true
  | .optimized .. => false

def original : Certificate src low name sym u ds → CheckedProc
  | .direct im => im.root.proc
  | .optimized _ _ chain => chain.original

def target : Certificate src low name sym u ds → Checked
  | .direct _ => src
  | .optimized _ _ chain => chain.target.graph

def image : (c : Certificate src low name sym u ds) → Image (catalog src) c.target name sym u ds
  | .direct im => im
  | .optimized _ _ chain => chain.image
end Certificate

def inspect (src low : Checked) (name sym : String) (u : C.TranslationUnit) (ds : Option (List String) := none)
    (choices : List Optimization.Worker := []) : Result (Certificate src low name sym u ds) := do
  let read := fun p => MappedC.Bodies.Providers.inspect (catalog src) p name sym u ds
  if let .ok image := read src then return .direct image
  if covers : Covers (catalog src) src then
    let attempt (g : Checked) (via : g = low ∨ proposal low name sym u = some g) (settings : List Optimization.Worker) :
        Result (Certificate src low name sym u ds) := do
      let chain ← composeWith src g name sym u (fun p _ => read p) settings .byValue
      return .optimized covers via chain
    let first := attempt low (.inl rfl) choices
    match first with
    | .ok _ => first
    | .error _ =>
      match eq : proposal low name sym u with
      | none => first
      | some proposed => attempt proposed (.inr eq) (Decisions.arguments low name choices)
  else throw "incompatible source declarations of a provider"

abbrev Issued (src : Checked) (l : Lowering) (name : String) :=
  (e : Emitted l) × Certificate src l.graph name (l.toModule.symbol name) e.unit none

def verify (src : Checked) (l : Lowering) (name : String) (raw := Emitted.read l) : Result (Issued src l name) := do
  let made ← raw
  let cert ← inspect src l.graph name (l.toModule.symbol name) made.unit (choices := Optimization.choices l)
  return ⟨made,cert⟩

end Vive.Compiler.Rendered.Aggregates
