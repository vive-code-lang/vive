-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Sites.Step

/-! From physical files to the selected public export and each of
its managed release sites. Every realizable drop has a typed
statement in every active C profile and a checked callee. -/
namespace ViveProofs.ABI.Resources.Sites

open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Releases (Covers validate)
open Native.Resources.Sites (Site At Required signature)
open Vive.C.Service (Profile)
open Vive.C.Resources (Location)
open Vive.C.Resources.Sites (parse type? variables)
open Optimizer.Workers (Frame)

structure File (files : Vive.Source.Files) (root : String) (req : Request) where
  source : Checked
  compiled : Vive.Compiler.fromFiles files = .ok source
  graph : Checked
  selected : ∃ names, source.reachableNamed root = .ok (graph,names)
  entry : Native.Callable
  product : Vive.C.Export
  issued : req.emit source root = .ok product
  emission : Exports.Emission req source graph root entry product
  covered : Covers entry.lowering product.unit

theorem of_validation {source : Checked} (compiled : Vive.Compiler.fromFiles files = .ok source)
    (selected : source.reachableNamed root = .ok (graph,names)) (ready : req.prepare graph root = .ok entry)
    (issued : req.emit source root = .ok product)
    (ok : (validate entry.lowering product.unit).isOk) :
    ∃ file : File files root req, file.product = product ∧ file.entry = entry := by
  cases hit : validate entry.lowering product.unit with
  | error why => rw [hit] at ok; contradiction
  | ok proof =>
    exact ⟨⟨_,compiled,_,⟨_,selected⟩,_,_,issued,emitted selected ready issued,proof.down⟩,rfl,rfl⟩

def verifyFiles (files : Vive.Source.Files) (root : String) (req : Request := {symbol := "vive_entry"}) :
    Result (File files root req) := do
  let ⟨p,compiled⟩ ← Result.attach (Vive.Compiler.fromFiles files)
  let ⟨(g,names),selected⟩ ← Result.attach (p.reachableNamed root)
  let ⟨e,ready⟩ ← Result.attach (req.prepare g root)
  let ⟨code,issued⟩ ← Result.attach (req.emit p root)
  let proof ← (validate e.lowering code.unit).mapError (fun h => s!"{h.procedure}: {h.reason}")
  return ⟨p,compiled,g,⟨names,selected⟩,e,code,issued,emitted selected ready issued,proof.down⟩

variable (file : File files root req)

theorem File.captures (member : frame ∈ file.entry.lowering.workerFrames) (site : At frame.proc s)
    (ran : Required file.entry.lowering.graph frame.proc s.pc) (p : Profile) :
    Nonempty (Prepared file.entry.lowering file.product.unit frame s p) :=
  file.covered frame member s site ran p

theorem Prepared.provenance (c : Prepared l u f s p) :
    ∃ raw, Exports.Occurs raw u.render ∧
      Vive.C.WorkerSource.parse p raw (signature (l.emitter f)) = some c.packet.fn ∧
      ∃ tokens, c.packet.fn.labels.lookup (Vive.C.label s.pc) = some tokens ∧
        parse tokens = some c.packet.found.call ∧
        type? (Vive.C.Resources.read u.declarations).types (variables (signature (l.emitter f)) c.packet.fn)
          c.place = some (l.layout.ctype s.ty) := by
  obtain ⟨raw,member,tokens,active,lookup,parsed⟩ := c.packet.origin
  exact ⟨raw,Exports.inUnit _ member,active,tokens,lookup,parsed,c.packet.found.type_⟩

def Callee (u : Vive.C.TranslationUnit) (ty : Ty) (alias name : String) :=
  (ty = .owner ∧ alias = "vv_owner" ∧ name = "vv_owner_drop") ∨
    ∃ fn loc part, (Vive.C.Resources.read u.declarations).find? name = some (fn,loc) ∧
      Location.get? u.declarations loc = some part ∧ Declared u part ∧
        ∃ rest, part = fn.header ++ rest ∧ Vive.C.Destructors.Sequence Vive.C.Resources.action rest fn.body [.symbol "}"]

private theorem callee (m : Vive.Compiler.Rendered.Releases.Method (Vive.C.Resources.read u.declarations) l ty) :
    Callee u ty (l.layout.ctype ty) (Native.Resources.Sites.expected l.layout ty) := by
  cases m with
  | owner alias => exact .inl ⟨rfl,alias,rfl⟩
  | named h d =>
    rw [Vive.Compiler.Rendered.Releases.target h]
    obtain ⟨fn,loc,hit⟩ := d.issued
    obtain ⟨part,found,source,steps⟩ := Vive.C.Resources.body_issued hit
    exact .inr ⟨fn,loc,part,hit,found,occurs source,steps⟩

theorem Prepared.callee (c : Prepared l u f s p) :
    Callee u s.ty (l.layout.ctype s.ty) c.packet.found.call.symbol := by
  rw [c.packet.found.verifier.2.1]
  exact Sites.callee c.method

end ViveProofs.ABI.Resources.Sites
