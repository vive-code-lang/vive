-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Emitted
import Vive.C.Resources.Registry
import Vive.C.WorkerSource
import Vive.Certification
import Vive.Certification.Traversal

/-! A storage instruction certificate belongs to a complete label in
    a selected worker. Identical preprocessed workers share a check. -/
namespace Vive.Compiler.Rendered
open Core Native
open C.WorkerSource (Labels)
open C.Resources (Types)

def signature (e : Emitter) := e.signature (if e.frames.privateBanks.contains e.proc.decl.name then "_body" else "")

structure Survey (S B : Type) where
  name : String
  sites : CheckedProc → List (Nat × S)
  packet : Types → C.Scalar.Tokens → Option B
  Local : Types → Emitter → Nat → S → B → Type
  check : ∀ ts e pc site b, Option (Local ts e pc site b)

namespace Survey
variable (c : Survey S B) (ts : Types) (e : Emitter)

def Found (ls : Option Labels) (row : Nat × S) :=
  ∃ b, ls.bind (C.WorkerSource.fromLabels (c.packet ts) · (C.label row.1)) = some b ∧
    Nonempty (c.Local ts e row.1 row.2 b)

def worker (texts : List String) :=
  ∀ p : C.Service.Profile, ∀ row ∈ c.sites e.proc,
    c.Found ts e (C.WorkerSource.labelsAt texts p (signature e)) row

def inspectWorker (texts : List String) : Certification.Result (PLift (c.worker ts e texts)) := do
  let rows := c.sites e.proc
  if h : rows.isEmpty then return ⟨by simp [rows] at h; simp [worker,h]⟩
  match raw : C.WorkerSource.definition texts (signature e) with
  | none => throw ⟨e.proc.decl.name,none,"missing C definition of the " ++ c.name ++ " worker"⟩
  | some text =>
    let got ← C.WorkerSource.checkProfiles text (signature e)
      (P := fun fn => ∀ row ∈ c.sites e.proc, c.Found ts e (fn.map (·.labels)) row) fun p fn =>
        Certification.all (P := c.Found ts e (fn.map (·.labels))) (fun row =>
          let issue := fun why => Certification.Failure.mk e.proc.decl.name row.1 (why ++ " in " ++ p.name)
          match read : (fn.map (·.labels)).bind (C.WorkerSource.fromLabels (c.packet ts) · (C.label row.1)) with
          | some b =>
            match c.check ts e row.1 row.2 b with
            | some cert => .ok ⟨⟨b,read,⟨cert⟩⟩⟩
            | none => .error (issue (c.name ++ " operands, guard, leaf transfers or continuations differ"))
          | none => .error (issue ("missing typed " ++ c.name ++ " at the emitted label"))) rows
    return ⟨by unfold worker C.WorkerSource.labelsAt; rw [raw]; exact got.down⟩

def Covers (l : Lowering) (unit : C.TranslationUnit) :=
  ∀ f ∈ l.workerFrames, c.worker (C.Resources.read unit.declarations).types (l.emitter f) unit.definitions

def validate (l : Lowering) (unit : C.TranslationUnit) : Certification.Result (PLift (c.Covers l unit)) :=
  let ts := (C.Resources.read unit.declarations).types
  Certification.all (fun f => c.inspectWorker ts (l.emitter f) unit.definitions) l.workerFrames

structure Verified (l : Lowering) where
  product : Emitted l
  complete : c.Covers l product.unit

def verify (l : Lowering) (root : String) (product := Emitted.read l) : Certification.Result (c.Verified l) :=
  match product with
  | .error why => .error ⟨root,none,why⟩
  | .ok out => do return ⟨out,(← c.validate l out.unit).down⟩

end Survey
end Vive.Compiler.Rendered
