-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Frames
import Vive.Core.Syntax.Map
import Vive.Core.LiteralTable

/-! Read a physical signature independently of any retained Surface body. -/
namespace Vive.Compiler.Correspondence.Physical
open Core

private def imports (m : Source.Module) : List Vive.Std.Library := Id.run do
  let mut libs := []
  for d in m.declarations do
    let "import" :: names := d.words | break
    if let [name] := names then
      if let .ok lib := Vive.Std.Library.resolve name then libs := lib :: libs
  return libs

/-- Resolve the header with the same frame schemas and inferred slot types
    as the other workers in the captured files. -/
def frame (catalog : Catalog) (worker : String) (m : Source.Module) (d : Source.Declaration)
    (p : Source.Procedure) (params : List String) : Result Frame.Source := do
  let file := m.file.getD ""
  let (environment,layouts) ← catalog.scope file worker
  let s : Frame.Source :=
    {signature := p.frame,params,declaration := {d with procedure := some p},
     environment,layouts := layouts.schemas,inheritedProgress := layouts.inherited.contains worker,
     imports := imports m, body := default}
  let expanded := if Frontend.Layouts.grouped p.frame || Frontend.Layouts.needsType p then
      layouts.signature file s else pure p.frame
  let types := params.foldl Surface.Frame.TypeNames.erase environment.calls.nominals
  return {s with signature := types.signature (← expanded)}

/-- A byte map and a literal table each imply one fixed calling convention.
    Interpret it from the declaration without reading the generated worker. -/
def header (d : Source.Declaration) : Result Source.Procedure := do
  let retained : Source.Exit := ⟨true,[]⟩
  match d.words with
  | "proc" :: _ => d.parseProcedure
  | ["table",n,w] =>
    let _ ← Core.tableWidth w
    return ⟨n,{entry := [place "index" "word"],ok := retained,err := retained},false⟩
  | "map" :: args =>
    let m ← Syntax.MapHeader.parse args
    let views := if m.src == "inplace" then [place "plane" "mutbytes"]
      else [place "src" "bytes",place "dst" "mutbytes"]
    let context := m.capture.toList.map fun c => place "context" c.ty.spelling
    let entry := views ++ context ++ [place "out" "word" false]
    return ⟨m.name,{entry,ok := ⟨true,["out"]⟩,err := retained,spawn? := m.spawn?},false⟩
  | _ => throw "expected a physical procedure, byte map or literal table"
where
  place (name ty : String) (live := true) : Source.Field := .slot {name,type := some ty,live}

/-- A declaration names its worker before the signature. This distinguishes
    template expansions with the same file and location. -/
theorem header_name (made : header d = .ok p) : d.words[1]? = some p.name := by
  unfold header at made
  dsimp only at made
  split at made <;> try contradiction
  · rename_i args row
    cases args with
    | nil => simp [Source.Declaration.parseProcedure,row,Source.Line.problem] at made
    | cons name args =>
      simp only [Source.Declaration.parseProcedure,row,Source.Declaration.readSignature] at made
      obtain ⟨_,_,eq⟩ := Result.bind_ok made
      rw [← Except.ok.inj eq,row]; rfl
  · rename_i _ _ row
    obtain ⟨_,_,eq⟩ := Result.bind_ok made
    rw [← Except.ok.inj eq,row]; rfl
  · rename_i _ row
    obtain ⟨_,parse,eq⟩ := Result.bind_ok made
    rw [← Except.ok.inj eq,row]
    unfold Syntax.MapHeader.parse at parse
    dsimp only at parse
    split at parse <;> try contradiction
    split at parse <;> try contradiction
    obtain ⟨_,_,next⟩ := Result.bind_ok parse
    obtain ⟨_,valid,ready⟩ := Result.bind_ok next
    unfold SourceSlots.declaration at valid
    obtain ⟨_,_,same⟩ := Result.bind_ok valid
    split at ready <;> try contradiction
    rw [← Except.ok.inj ready,← Except.ok.inj same]; rfl

/-- Both declarations use the same worker identity and type parameters.
    Neither has a logical transfer plan. -/
abbrev Linked (catalog : Catalog) (q : Proc) (p : Source.Procedure) (key : ProcedureName) :=
  catalog.tables.names.locals[(q.origin,key.name)]? = some q.name ∧ key.params = q.params ∧
    p.frame.logical.isNone ∧ q.takenInputs?.isNone

/-- The captured header belongs to the linked worker's file and site. -/
def Retained (catalog : Catalog) (q : CheckedProc) (s : Frame.Source) : Prop :=
  ∃ ms m d p, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧ d ∈ m.declarations ∧
    d.header.location = q.decl.location ∧ header d = .ok p ∧
    ∃ key, declaredProc p.name = .ok key ∧ Linked catalog q.decl p key ∧
      frame catalog q.decl.name m d p key.params = .ok s

structure Certificate (catalog : Catalog) (q : CheckedProc) where
  source : Frame.Source
  retained : Retained catalog q source
  contract : Frame.Contract source q

/-- Reading the identified header produces the checked entry and both exit masks. -/
theorem Certificate.ports (cert : Certificate catalog q) :
    ∃ s, Retained catalog q s ∧ s.ports = .ok (q.decl.args.map (Frame.Port.ofSlot q.decl)) :=
  ⟨cert.source,cert.retained,by rw [cert.contract.parsed,cert.contract.same]⟩

/-- No names or inherited promises are taken from checked instructions. -/
theorem Certificate.scope (cert : Certificate catalog q) :
    ∃ layouts, catalog.scope q.decl.origin q.decl.name = .ok (cert.source.environment,layouts) ∧
      cert.source.inheritedProgress = layouts.inherited.contains q.decl.name := by
  obtain ⟨_,_,_,_,_,_,file,_,_,_,_,_,_,ready⟩ := cert.retained
  unfold frame at ready
  obtain ⟨⟨env,layout⟩,lookup,made⟩ := Result.bind_ok ready
  dsimp only at made
  obtain ⟨sig,_,made⟩ := Result.bind_ok made
  rw [← Except.ok.inj made]
  rw [file] at lookup
  exact ⟨layout,lookup,rfl⟩

def certify? (catalog : Catalog) (q : CheckedProc) : Option (Result (Certificate catalog q)) := do
  let ⟨ms,read⟩ ← (Result.attach catalog.tables.modules.get).toOption
  ms.attach.findSome? fun ⟨m,mem⟩ => do
    if file : m.file = some q.decl.origin then
      m.declarations.attach.findSome? fun ⟨d,decl⟩ => do
        if site : d.header.location = q.decl.location then
          let ⟨name,spelled⟩ ← d.words[1]?.attach
          let ⟨key,named⟩ ← (Result.attach (declaredProc name)).toOption
          if target : catalog.tables.names.locals[(q.decl.origin,key.name)]? = some q.decl.name then
            let ⟨p,parsed⟩ ← (Result.attach (header d)).toOption
            if raw : key.params = q.decl.params ∧ p.frame.logical.isNone ∧ q.decl.takenInputs?.isNone then
              return do
                let ⟨s,ready⟩ ← Result.attach (frame catalog q.decl.name m d p key.params)
                let c ← Frame.contract s q
                have same : p.name = name := Option.some.inj ((header_name parsed).symm.trans spelled)
                return ⟨s,⟨ms,m,d,p,read,mem,file,decl,site,parsed,key,same.symm ▸ named,⟨target,raw⟩,ready⟩,c⟩
            else none
          else none
        else none
    else none

end Vive.Compiler.Correspondence.Physical
