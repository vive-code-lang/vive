-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Host.Optimization
import ViveProofs.Renderer.Header

/-! Link the public adapter and its worker to one supplied C header.
The linked evaluator executes the helper bodies selected by the
target's preprocessor and builtin profiles. -/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Native.MappedC Reference
open Vive.C.Mapped (Heap)
open Vive.C.Mapped.Body (Space)
open Vive.C.Scalar (Store TupleResult)
open Vive.C.Scalar.Header
open Vive.Compiler.Rendered (Request)
variable {input : Checked} {name : String} {req : Request}

structure Runtime (profile : Profile) (bits : Counters.Profile) (text : String) where
  ranges : Vive.C.Views.Runtime.Checked profile.clang text
  choices : Selection.Checked profile text
  scans : Counters.Checked bits text

def runtime? (profile : Profile) (bits : Counters.Profile) (text : String) : Option (Runtime profile bits text) := do
  return ⟨← Vive.C.Views.Runtime.inspect? profile.clang text,← Selection.inspect profile text,← Counters.inspect bits text⟩

def execute (product : Vive.C.Export) (args : List Vive.C.Mapped.Kind) (profile : Profile) (bits : Counters.Profile) (text : String)
    (hints : Vive.C.Scalar.Helpers) (heap : Heap) (space : Space) (caller : Store) (fuel : Nat) : Option TupleResult := do
  let choices ← readLibrary profile text
  let scans ← Counters.read bits text
  let actual := scans.link (choices.link hints.known) 64
  Bodies.runStatus product args text profile.clang hints heap space caller fuel actual

def linked (e : Export input name req issued_) := execute e.product e.image.args

variable {profile : Profile} {e : Export input name req issued_} {heap : Heap} {space : Space} {caller : Store}

theorem linked_eq (rt : Runtime profile bits text) :
    linked e profile bits text hints heap space caller fuel =
      Bodies.runStatus e.product e.image.args text profile.clang hints heap space caller fuel := by
  have actual := Renderer.Header.runtime_link rt.choices rt.scans (Nat.le_refl 64) hints.known
  simp [linked,execute,rt.choices.parsed,rt.scans.parsed,actual]

theorem linked_answers_iff (rt : Runtime profile bits text) (hints : Vive.C.Scalar.Helpers)
    (sized : e.loans.Sized heap) (ok : e.loans.Admitted heap)
    (objects : ¬e.byValue → Tuple.Writable (e.wrapper.destinations heap) caller e.image.count)
    (c : Vive.Compiler.Rendered.Host.Certificate e) (repr_ : initial c.head space heap xs) :
    Reports input name xs policy reply ↔ ∃ fuel result, linked e profile bits text hints heap space caller fuel = some result ∧
      Tuple.Reply e.byValue e.image.count (e.wrapper.destinations heap) caller result reply := by
  simp only [linked_eq rt]
  exact answers_iff rt.ranges hints sized ok objects c repr_

end ViveProofs.ABI.Mapped.Host
