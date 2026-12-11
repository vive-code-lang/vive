-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Selection
import Vive.C.Exchange.Locator
import Vive.Certification
import Vive.Certification.Traversal

/-! Validate every planned transfer against its actual function and
label in each service profile. A function without conditional text
shares its certificate across the entire profile family. -/
namespace Vive.Compiler.Optimization.Exchange
open Core Native
open C.Service (Profile)
open C.WorkerSource (Labels functionAt)
open Optimizer.Workers (Frame)

def signature (e : Emitter) := e.signature (if e.frames.privateBanks.contains e.proc.decl.name then "_body" else "")

abbrev Row := Nat × Site

def Local (ts : C.Resources.Types) (e : Emitter) (row : Row) (b : Option C.Exchange.Block) :=
  ∃ op, b = some op ∧ Nonempty (CheckedSite ts e row.1 row.2 op)

def Matches (ts : C.Resources.Types) (e : Emitter) (rows : List Row) (ls : Option Labels) :=
  ∀ row ∈ rows, Local ts e row (ls.bind (C.WorkerSource.fromLabels (C.Exchange.Parser.packet ts) · (C.label row.1)))

def inspectLabels (ts : C.Resources.Types) (e : Emitter) (rows : List Row) (profile : Profile)
    (ls : Option Labels) : Certification.Result (PLift (Matches ts e rows ls)) :=
  Certification.all (P := fun row => Local ts e row (ls.bind (C.WorkerSource.fromLabels (C.Exchange.Parser.packet ts) · (C.label row.1)))) (fun row =>
    let issue := fun why => Certification.Failure.mk e.proc.decl.name row.1 (why ++ " in " ++ profile.name)
    match parsed : ls.bind (C.WorkerSource.fromLabels (C.Exchange.Parser.packet ts) · (C.label row.1)) with
    | some b =>
      match row.2.check ts e row.1 b with
      | some cert => .ok ⟨⟨b,parsed,⟨cert⟩⟩⟩
      | none => .error (issue "exchange operands, guard, leaf transfers or continuations differ")
    | none => .error (issue "missing typed exchange at the emitted label")) rows

def Profiles (ts : C.Resources.Types) (e : Emitter) (rows : List Row) (raw : Option String) :=
  ∀ p : Profile, Matches ts e rows (raw.bind (functionAt p · (signature e)))

def inspectProfiles (ts : C.Resources.Types) (e : Emitter) (rows : List Row) (raw : Option String) :
    Certification.Result (PLift (Profiles ts e rows raw)) := do
  match raw with
  | none => throw ⟨e.proc.decl.name,none,"missing C definition of the exchange worker"⟩
  | some text =>
    let test_ := fun p => inspectLabels ts e rows p (functionAt p text (signature e))
    if plain_ : text.contains '#' = false then
      let same ← test_ {}
      return ⟨by
        intro p
        change Matches ts e rows (functionAt p text (signature e))
        rw [C.WorkerSource.plain plain_ p {}]
        exact same.down⟩
    let all ← Certification.all test_ Profile.all
    return ⟨fun p => all.down p (Profile.listed p)⟩

def worker (ts : C.Resources.Types) (texts : List String) (e : Emitter) :=
  Profiles ts e (sites e.proc) (C.WorkerSource.definition texts (signature e))

def inspectWorker (ts : C.Resources.Types) (texts : List String) (e : Emitter) :
    Certification.Result (PLift (worker ts texts e)) :=
  if h : sites e.proc = [] then .ok ⟨by simp [worker,Profiles,Matches,h]⟩
  else inspectProfiles ts e (sites e.proc) (C.WorkerSource.definition texts (signature e))

def Covers (l : Lowering) (unit : C.TranslationUnit) :=
  ∀ frame ∈ l.workerFrames, worker (C.Resources.read unit.declarations).types unit.definitions (l.emitter frame)

def validate (l : Lowering) (unit : C.TranslationUnit) : Certification.Result (PLift (Covers l unit)) :=
  let ts := (C.Resources.read unit.declarations).types
  Certification.all (fun f => inspectWorker ts unit.definitions (l.emitter f)) l.workerFrames

structure Verified (l : Lowering) where
  product : Rendered.Emitted l
  complete : Covers l product.unit

def verify (l : Lowering) (root : String) (product := Rendered.Emitted.read l) : Certification.Result (Verified l) :=
  match product with
  | .error why => .error ⟨root,none,why⟩
  | .ok out => do return ⟨out,(← validate l out.unit).down⟩

structure Linked {l : Lowering} (out : Rendered.Emitted l) (f : Frame) (pc : Nat) (site : Site) (p : Profile) where
  block : C.Exchange.Block
  decoded : C.Exchange.readAt out.unit p (signature (l.emitter f)) (C.label pc) = some block
  checked : CheckedSite (declarations out) (l.emitter f) pc site block

theorem Verified.selected {l : Lowering} {f : Frame} {site : Site} (v : Verified l) (chosen : f ∈ l.workerFrames)
    (code : f.proc.code[pc]? = some site.instruction) (p : Profile) : Nonempty (Linked v.product f pc site p) := by
  obtain ⟨b,sel,⟨proof⟩⟩ := v.complete f chosen p (pc,site) ((inventory f.proc).mpr code)
  exact ⟨⟨b,sel,proof⟩⟩

end Vive.Compiler.Optimization.Exchange
