-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Resources
import ViveProofs.ABI.Resources.Execution
import ViveProofs.ABI.Resources.Snapshots
import Vive.C.Resources.Container
import ViveProofs.ABI.Inputs
import ViveProofs.Exports.Emission
import ViveProofs.Exports.Source

/-! Bind the resource release theorem to physical input files, the
selected callable and its actual emitted C declarations. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Resources (Destructor Law Reader direct ordinary inspectWith inspectAllWith)
open Vive.C.Mapped.Owners.Runtime (Checked)
open ViveProofs.ABI.Mapped.Owners (Paired)

structure File (files : Vive.Source.Files) (root : String) (req : Request) (ty : Ty) (law : Law := ordinary) where
  source : Vive.Core.Checked
  built : Vive.Compiler.fromFiles files = .ok source
  graph : Vive.Core.Checked
  selected : ∃ names, source.reachableNamed root = .ok (graph,names)
  entry : Native.Callable
  prepared : req.prepare graph root = .ok entry
  product : Vive.C.Export
  issued : req.emit source root = .ok product
  dtor : Destructor (Vive.C.Resources.read product.unit.declarations) entry.lowering ty law

def verifyWith (certify : ∀ r l, Reader law r l) (files : Vive.Source.Files) (root : String) (ty : Ty) (req : Request := {symbol := "vive_entry"}) :
    Result (File files root req ty law) := do
  let ⟨p,source⟩ ← Result.attach (Vive.Compiler.fromFiles files)
  let ⟨(g,names),selected⟩ ← Result.attach (p.reachableNamed root)
  let ⟨e,ready⟩ ← Result.attach (req.prepare g root)
  let ⟨code,issued⟩ ← Result.attach (req.emit p root)
  let match_ ← inspectWith (certify (Vive.C.Resources.read code.unit.declarations) e.lowering) ty
  return ⟨p,source,g,⟨names,selected⟩,e,ready,code,issued,match_⟩

def verifyFiles (files : Vive.Source.Files) (root : String) (ty : Ty) (req : Request := {symbol := "vive_entry"}) :=
  verifyWith direct files root ty req

open Vive.Compiler.Rendered.Resources (selection inspectAll)

theorem of_inspection (compiled : Vive.Compiler.fromFiles files = .ok source)
    (selected : source.reachableNamed root = .ok (graph,names)) (ready : req.prepare graph root = .ok entry)
    (issued : req.emit source root = .ok product)
    (reader : Reader law (Vive.C.Resources.read product.unit.declarations) entry.lowering)
    (ok : (inspectAllWith reader).all (·.checked.isOk))
    (member : ty ∈ selection entry.lowering) :
    ∃ f : File files root req ty law, f.product = product ∧ f.entry = entry := by
  obtain ⟨dtor,_⟩ := Vive.Compiler.Rendered.Resources.completeWith reader ok member
  exact ⟨⟨source,compiled,graph,⟨names,selected⟩,entry,ready,product,issued,dtor⟩,rfl,rfl⟩

theorem of_selection (compiled : Vive.Compiler.fromFiles files = .ok source)
    (selected : source.reachableNamed root = .ok (graph,names)) (ready : req.prepare graph root = .ok entry)
    (issued : req.emit source root = .ok product)
    (ok : (inspectAll (Vive.C.Resources.read product.unit.declarations) entry.lowering).all (·.checked.isOk))
    (member : ty ∈ selection entry.lowering) :
    ∃ f : File files root req ty, f.product = product ∧ f.entry = entry :=
  of_inspection compiled selected ready issued (direct _ _) ok member

section Provenance

variable (f : File files root req ty law)

theorem emitted (hit : source.reachableNamed root = .ok (g,names)) (ready : req.prepare g root = .ok e)
    (issued : req.emit source root = .ok product) : Exports.Emission req source g root e product := by
  obtain ⟨graph,_,entry,chosen,sent⟩ := Exports.emission issued
  have same := (Prod.mk.inj (Except.ok.inj (chosen.symm.trans hit))).1
  subst graph
  have value := Except.ok.inj (sent.prepared.symm.trans ready)
  subst entry
  exact sent

theorem File.emission : Exports.Emission req f.source f.graph root f.entry f.product := by
  obtain ⟨_,hit⟩ := f.selected
  exact emitted hit f.prepared f.issued

def Declared (unit : Vive.C.TranslationUnit) (part : Vive.C.Scalar.Tokens) :=
  ∃ text, Exports.Occurs text unit.render ∧
    ∃ before after_, Vive.C.Scalar.Lexer.tokenize text = some (before ++ part ++ after_)

theorem occurs {unit : Vive.C.TranslationUnit} (h : Issued unit.declarations p) : Declared unit p := by
  obtain ⟨block,decl,segment,part_,rest⟩ := h
  have phrase := Exports.member_text "\n" (fragments block) part_
  rw [original] at phrase
  exact ⟨segment,phrase.trans (Exports.unit_piece unit (List.mem_append_left _ decl)),rest⟩

def Definition (unit : Vive.C.TranslationUnit) (alias : String) : Origin → Prop
  | .issued layout => ∃ part, Declared unit part ∧ typedef part = some (alias,layout)
  | .header k => alias = k.cType

private theorem defined {unit : Vive.C.TranslationUnit}
    (hit : (Vive.C.Resources.read unit.declarations).types.origin alias = some source_) :
    Definition unit alias source_ := by
  cases source_ with
  | issued l =>
    obtain ⟨p,member,decl⟩ := type_issued (origin_issued hit)
    exact ⟨p,occurs member,decl⟩
  | header k => exact origin_header hit

theorem File.runtime_type (rt : Vive.C.Resources.Header.Checked header) (origin : f.dtor.declaration = .header k) :
    f.entry.lowering.layout.ctype ty = k.cType ∧ Vive.C.Resources.Header.defined header k :=
  ⟨origin_header (by rw [f.dtor.parsed,origin]),rt.layout k⟩

theorem File.declarations :
    Definition f.product.unit (f.entry.lowering.layout.ctype ty) f.dtor.declaration ∧
    (∃ part, Location.get? f.product.unit.declarations f.dtor.location = some part ∧ Declared f.product.unit part ∧
      ∃ rest, part = f.dtor.fn.header ++ rest ∧
      Vive.C.Destructors.Sequence action rest f.dtor.fn.body [.symbol "}"]) := by
  obtain ⟨d,where_,def_,body⟩ := body_issued f.dtor.found
  exact ⟨defined f.dtor.parsed,⟨d,where_,occurs def_,body⟩⟩

end Provenance

variable (f : File files root req ty)

def steps (output : Result Vive.C.Export) (header alias symbol : String) (payload : Payload) := do
  let e ← output.toOption
  let lib ← Vive.C.Resources.Header.read header
  let p ← (Vive.C.Resources.read e.unit.declarations).plan alias symbol
  p.runBy lib.link payload

theorem File.steps (rt : Vive.C.Resources.Header.Checked header)
    (rep : Represents f.dtor.checked.shape x value) :
    ViveProofs.ABI.Resources.steps (req.emit f.source root) header (f.entry.lowering.layout.ctype ty)
        (f.entry.lowering.layout.dropName ty) x = some (x.cleared,x.trace) := by
  have seen : (req.emit f.source root).toOption = some f.product := congrArg Except.toOption f.issued
  unfold ViveProofs.ABI.Resources.steps
  rw [seen,rt.parsed]
  change ((Vive.C.Resources.read f.product.unit.declarations).plan _ _).bind
    (fun p => p.runBy Vive.C.Resources.Header.Library.expected.link x) = _
  rw [Vive.C.Resources.Header.links,f.dtor.checked.destructor]
  exact rep.performs

def dispose (output : Result Vive.C.Export) (header : String) (observe : Bool) (alias sym : String)
    (payload : Payload) (book : Vive.C.Mapped.Owners.Ledger) := do
  let e ← output.toOption
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe header
  let stores ← Vive.C.Resources.Header.read header
  let plan ← (Vive.C.Resources.read e.unit.declarations).plan alias sym
  plan.execute api.link payload book stores.link

theorem File.disposes (rt : Vive.C.Mapped.Owners.Runtime.Checked observe header)
    (stores : Vive.C.Resources.Header.Checked header)
    (rep : Represents f.dtor.checked.shape x value) (prior : Paired book m) :
    dispose (req.emit f.source root) header observe (f.entry.lowering.layout.ctype ty)
        (f.entry.lowering.layout.dropName ty) x book = some (x.cleared,applied book x.trace) ∧
      Paired (applied book x.trace) (Reference.release value m) := by
  have seen : (req.emit f.source root).toOption = some f.product := congrArg Except.toOption f.issued
  unfold dispose
  rw [seen,rt.read,stores.parsed]
  change ((Vive.C.Resources.read f.product.unit.declarations).plan _ _).bind
    (fun p => p.execute rt.library.link x book Vive.C.Resources.Header.Library.expected.link) = _ ∧ _
  rw [Vive.C.Resources.Header.links]
  exact linked rt f.dtor.checked rep prior

end ViveProofs.ABI.Resources
