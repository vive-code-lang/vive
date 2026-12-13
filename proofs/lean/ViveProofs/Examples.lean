-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Examples.Division
import Vive.Compiler.Correspondence.Sources.Files
import Vive.Compiler.Correspondence.Expression.Framed
import Vive.Compiler.Check
import Vive.Core.KeyLower

/-! A proof for `surface/spec/examples/checked-division.vive`. Read a captured
    file with the production compiler and specialize both entry points together.
    Compare the resolved expressions with the selected instructions using the
    compiler's translation validator. Only the meanings of the two expressions
    matter here. Register allocation and jump targets can vary. -/

namespace ViveProofs.Examples.Division

open Vive.Core Reference
open Vive.Compiler.Correspondence

/-- The two procedures share the graph selected for the captured sources. -/
structure Linked (files : Vive.Source.Files) where
  input : Checked
  graph : Checked
  named : Selection.Names
  loaded : Vive.Compiler.fromFiles files = .ok input
  selected : input.specializeRoots ["quotient","remainder"] = .ok (graph,named)

/-- The source expression and the checked procedure belong to the same name. -/
structure Definition (link : Linked files) (name : String) (rem : Bool) where
  source : Expression.Source
  proc : CheckedProc
  frame : Frame.Source
  read : fileSources files link.input name = .ok (.framed frame)
  authored : frame.expression link.input = .ok source
  found : link.graph.findProc? name = some proc
  cert : Certificate rem (source.concrete link.named) proc

private def definition (link : Linked files) (name : String) (rem : Bool) :
    Result (Definition link name rem) := do
  match read : fileSources files link.input name with
  | .error e => throw e
  | .ok (.value _) => throw s!"{name} needs a logical function"
  | .ok (.framed frame) =>
    let ⟨source,authored⟩ ← Result.attach (frame.expression link.input)
    match found : link.graph.findProc? name with
    | none => throw s!"missing procedure '{name}'"
    | some proc =>
      let c := source.concrete link.named
      let t ← Expression.certify c proc
      if h : c.fn.params.size = 2 ∧ t.body = body rem then
        return ⟨source,proc,frame,read,authored,found,⟨t,h.1,h.2⟩⟩
      else throw s!"{name} must divide its first argument by its second and return the designated result"

structure Program (files : Vive.Source.Files) where
  link : Linked files
  quotient : Definition link "quotient" false
  remainder : Definition link "remainder" true

def certify (files : Vive.Source.Files) : Result (Program files) := do
  match loaded : Vive.Compiler.fromFiles files with
  | .error e => throw e
  | .ok input =>
    match selected : input.specializeRoots ["quotient","remainder"] with
    | .error e => throw e
    | .ok (graph,named) =>
      let link := Linked.mk input graph named loaded selected
      return ⟨link, ← definition link "quotient" false, ← definition link "remainder" true⟩

/-- Given successful validation of the snapshot, each named procedure
    terminates and preserves memory for all 64-bit operands. Both refuse
    exactly at zero. Otherwise their results satisfy Euclidean division. -/
theorem specification (accepted : (certify files).isOk) :
    ∃ p : Program files, certify files = .ok p ∧
      ∀ (policy : RunPolicy) (mem : Memory) (a b : UInt64),
        if b = 0 then
          Returns p.link.graph policy p.quotient.proc mem a b none ∧
          Returns p.link.graph policy p.remainder.proc mem a b none
        else
          ∃ q r : UInt64, Returns p.link.graph policy p.quotient.proc mem a b (some q) ∧
            Returns p.link.graph policy p.remainder.proc mem a b (some r) ∧
            b.toNat * q.toNat + r.toNat = a.toNat ∧ r.toNat < b.toNat := by
  cases h : certify files with
  | error e => simp [h, Except.isOk, Except.toBool] at accepted
  | ok p =>
    refine ⟨p,rfl,?_⟩
    intro policy mem a b
    split
    · rename_i zero
      constructor
      · simpa [answer,zero] using executes p.quotient.cert p.link.graph policy mem a b
      · simpa [answer,zero] using executes p.remainder.cert p.link.graph policy mem a b
    · rename_i nz
      exact euclidean p.quotient.cert p.remainder.cert p.link.graph policy mem a b nz

end ViveProofs.Examples.Division
