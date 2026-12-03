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

inductive Certificate (src low : Checked) (name sym : String) (u : C.TranslationUnit) (ds : Option (List String)) where
  | direct (image : Image (catalog src) src name sym u ds)
  | optimized (covered : Covers (catalog src) src) (chain : Chain src low name sym u ds)

namespace Certificate
def isDirect : Certificate src low name sym u ds → Bool
  | .direct .. => true
  | .optimized .. => false

def original : Certificate src low name sym u ds → CheckedProc
  | .direct im => im.root.proc
  | .optimized _ chain => chain.original

def target : Certificate src low name sym u ds → Checked
  | .direct _ => src
  | .optimized _ chain => chain.target.graph

def image : (c : Certificate src low name sym u ds) → Image (catalog src) c.target name sym u ds
  | .direct im => im
  | .optimized _ chain => chain.image
end Certificate

def inspect (src low : Checked) (name sym : String) (u : C.TranslationUnit) (ds : Option (List String) := none)
    (choices : List Optimization.Worker := []) : Result (Certificate src low name sym u ds) := do
  let read := fun p => MappedC.Bodies.Providers.inspect (catalog src) p name sym u ds
  if let .ok image := read src then return .direct image
  if covers : Covers (catalog src) src then
    let chain ← composeWith src low name sym u (fun p _ => read p) choices .byValue
    return .optimized covers chain
  else throw "incompatible source declarations of a provider"

abbrev Issued (src : Checked) (l : Lowering) (name : String) :=
  (e : Emitted l) × Certificate src l.graph name (l.toModule.symbol name) e.unit none

def verify (src : Checked) (l : Lowering) (name : String) (raw := Emitted.read l) : Result (Issued src l name) := do
  let made ← raw
  let cert ← inspect src l.graph name (l.toModule.symbol name) made.unit (choices := Optimization.choices l)
  return ⟨made,cert⟩

end Vive.Compiler.Rendered.Aggregates
