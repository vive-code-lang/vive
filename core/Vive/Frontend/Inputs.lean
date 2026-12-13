-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SourceScope
import Vive.Core.Syntax.RawProc
import Vive.Source.Paths
import Vive.Source.Procedure

/-! Collect located declarations into their lexical module inventories
    before resolving names, types and bodies. -/
namespace Vive.Frontend
open Vive.Core
open Vive.Core.Syntax (RawProc)

structure RecordHeader extends Line where
  emptyValue? : Option (List (String × Int)) := none

structure BindingHeader extends Line where
  methodIssuer? : Option String := none
  targetIssuer? : Option String := none

instance : Coe Line BindingHeader := ⟨fun toLine => {toLine}⟩

structure Inputs where
  path : String
  dependencies : List String := []
  byteNames? : Option (List (String × String)) := none
  started : Bool := false
  imports : List Vive.Std.Library := []
  aliases : Array Line := #[]
  byteFields : Array Line := #[]
  records : Array RecordHeader := #[]
  procs : Array RawProc := #[]
  bindings : Array BindingHeader := #[]
  deriving Inhabited

/-- Attach the authored file and line to a Core instruction. The
    declaration and its reconstructed lexical commands share this address. -/
def locatedLine (path : String) (ln : Vive.Source.Line) : Line :=
  { location := Vive.Source.lineLocation (some (ln.file.getD path)) ln.number, content := ln.content }

def locatedHeader (path : String) (d : Vive.Source.Declaration) : Line :=
  {locatedLine path d.header with issuers := ((d.issuedIn path).map some).toArray}

/-- The declaration and its delegated worker can have distinct authors. -/
def locatedDelegate (ln : Line) (d : Vive.Source.Declaration) : Line :=
  let issuers := match d.callSites.back? with
    | none => ln.issuers
    | some (_,targets) => #[ln.issuedIn,targets[0]?.join]
  {ln with issuers}

def locatedRecord (path : String) (d : Vive.Source.Declaration) : RecordHeader :=
  {toLine := locatedDelegate (locatedHeader path d) d, emptyValue? := d.emptyValue?.map Prod.snd}

def locatedBinding (path : String) (d : Vive.Source.Declaration) : BindingHeader :=
  let issuer? := fun (i : Nat) => d.callSites.back?.bind fun (_,files) => files[i]?.join
  {toLine := locatedLine path d.header,methodIssuer? := issuer? 0,targetIssuer? := issuer? 1}

namespace Inputs

inductive Item where
  | skip
  | library (lib : Vive.Std.Library)
  | alias (line : Line)
  | byteFields (line : Line)
  | record (line : RecordHeader)
  | proc (raw : RawProc)
  | binding (line : BindingHeader)

/-- A renamed implementation keeps the interface labels. A qualified role
    expands its public path even if its implementation uses a flat slot. -/
def sourceSlots (d : Vive.Source.Declaration) (p : Vive.Source.Procedure) : List (String × String) :=
  match p.frame.logical.bind (·.inputPaths?) with
  | none => d.sourceSlots
  | some paths =>
    let qualified := paths.map fun path => (path.1,".".intercalate path.2)
    qualified ++ d.sourceSlots.filter (fun x => (paths.lookup x.1).isNone)

def ordinary (path : String) (d : Vive.Source.Declaration) (p : Vive.Source.Procedure) : RawProc :=
  let body := d.callSites.foldl (init := d.body.map (locatedLine path)) fun lines (i,issuers) =>
    lines.modify i fun l => {l with issuers}
  {header := locatedHeader path d,name := p.name,sourceName? := d.sourceName?,sourceSlots := sourceSlots d p,
   sig := [],frame := some p.frame,peer? := d.peer?,cold := p.cold,isPrivate := d.isPrivate,body}

def nominalHead : List String → Bool
  | "sealed" :: "mobile" :: kind :: _ | "sealed" :: kind :: _ => kind == "variant"
  | "private" :: "mobile" :: kind :: _ => kind == "record" || kind == "variant"
  | "private" :: kind :: _ => kind == "record" || kind == "resource" || kind == "variant"
  | "mobile" :: kind :: _ => kind == "record" || kind == "resource" || kind == "variant"
  | kind :: _ => ["record", "resource", "variant", "host", "opaque"].contains kind
  | [] => false

def importItem (loc dep : String) : Result Item := do
  if let .ok lib := Vive.Std.Library.resolve dep then return .library lib
  unless Vive.Source.FileImport.isPath dep && (System.FilePath.mk dep).isRelative do
    throw s!"{loc}: expected a standard library or a relative .vive import, got '{dep}'"
  return .skip

/-- Maps, tables, providers and methods contribute procedure roots. -/
def worker (path : String) (d : Vive.Source.Declaration) : Result RawProc := do
  let ln := locatedLine path d.header
  let loc := ln.location
  match ln.words with
  | "map" :: args | "private" :: "map" :: args =>
    problemAt loc (RawProc.mapping (locatedDelegate ln d) d.isPrivate d.sourceName? args)
  | "table" :: args | "private" :: "table" :: args =>
    let raw ← problemAt loc (RawProc.table ln d.isPrivate args d.isColumn)
    return {raw with sourceName? := d.sourceName?,body := d.body.map (locatedLine path)}
  | "private" :: "ambient" :: "fn" :: name :: "=" :: spelling :: expr =>
    problemAt loc (RawProc.ambient ln name spelling expr)
  | "private" :: "asm" :: args =>
    let raw ← problemAt loc (RawProc.assembly ln args (d.body.map (locatedLine path)))
    return {raw with frame := d.procedure.map (·.frame)}
  | "extern" :: _ | "private" :: "extern" :: _ =>
    let binding ← d.foreignBinding
    return {
      header := locatedDelegate ln d,name := binding.procedure.name,sourceName? := d.sourceName?,sig := [],frame := some binding.procedure.frame,
      isPrivate := d.isPrivate,nativeLeaf := some binding.target,foreignMode := binding.mode,
      callback := binding.callback,effect := binding.effect,abi := binding.abi}
  | "method" :: name :: sig | "private" :: "method" :: name :: sig =>
    return {header := ln,name,sourceName? := d.sourceName?,sig,frame := d.procedure.map (·.frame),isPrivate := d.isPrivate,isMethod := true}
  | words => throw s!"{loc}: {Syntax.expectedDeclaration words}"

def classify (path : String) (d : Vive.Source.Declaration) : Result Item := do
  let ln := locatedLine path d.header
  let loc := ln.location
  if d.words.head? == some "proc" then
    let some p := d.procedure | throw s!"{loc}: expected a procedure signature"
    if d.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
    return .proc (ordinary path d p)
  if nominalHead ln.words then return .record (locatedRecord path d)
  match ln.words with
  | "frame" :: _ | "codes" :: _ :: _ | ["static","table",_] => return .skip
  | ["import", dep] => importItem loc dep
  | "type" :: _ | "domain" :: _ => return .alias ln
  | "bytefields" :: _ => return .byteFields ln
  | "bind" :: _ => return .binding (locatedBinding path d)
  | _ => return .proc (← worker path d)

def append (doc : Inputs) : Item → Inputs
  | .skip => doc
  | .library lib => {doc with imports := lib :: doc.imports}
  | .record ln => {doc with records := doc.records.push ln}
  | .alias ln => {doc with aliases := doc.aliases.push ln}
  | .byteFields ln => {doc with byteFields := doc.byteFields.push ln}
  | .proc raw => {doc with procs := doc.procs.push raw}
  | .binding ln => {doc with bindings := doc.bindings.push ln}

def add (doc : Inputs) (d : Vive.Source.Declaration) : Result Inputs := do
  let item ← classify doc.path d
  if let .library _ := item then
    if doc.started then throw s!"{(locatedLine doc.path d.header).location}: imports must precede declarations"
  let started := doc.started || d.header.words.head? != some "import"
  return ({doc with started} : Inputs).append item

end Inputs

def parseModule (m : Vive.Source.Module) : Result Inputs :=
  m.declarations.foldlM Inputs.add {path := m.file.getD "", dependencies := m.dependencies,byteNames? := m.byteNames?}

end Vive.Frontend
