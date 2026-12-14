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
    (p : Source.Procedure) (params : List String) (slice? : Option Slices.Projection := none) : Result Frame.Source := do
  let file := m.file.getD ""
  let (environment,layouts) ← catalog.scope file worker
  let s : Frame.Source :=
    {signature := p.frame,params,declaration := {d with procedure := some p},
     environment,layouts := layouts.schemas,inheritedProgress := layouts.inherited.contains worker,
     imports := imports m, body := default}
  let expanded := if Frontend.Layouts.grouped p.frame || Frontend.Layouts.needsType p then
      layouts.signature file s else pure p.frame
  let types := params.foldl Surface.Frame.TypeNames.erase environment.calls.nominals
  return {s with signature := types.signature (← expanded),slice?}

/-- A shared header names the worker and its modifiers, with no frame operands. -/
def shared : List String → Bool
  | "proc" :: _ :: attrs => attrs.all fun a => a == "cold" || a == "deadlock_free"
  | _ => false

/-- A labelled implementation gets its signature from its shared interface.
    Byte maps and literal tables have fixed calling conventions. -/
def header (d : Source.Declaration) (implementation : List String → Option Source.Signature := fun _ => none) :
    Result Source.Procedure := do
  let retained : Source.Exit := ⟨true,[]⟩
  match d.words with
  | "proc" :: name :: attrs =>
    if shared d.words then
      let some sig := implementation d.words | throw "missing shared declaration"
      return ⟨name,sig,attrs.head? == some "cold"⟩
    d.parseProcedure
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
theorem header_name (made : header d implementation = .ok p) : d.words[1]? = some p.name := by
  unfold header at made
  dsimp only at made
  split at made <;> try contradiction
  · rename_i name attrs row
    split at made
    · split at made <;> try contradiction
      rw [← Except.ok.inj made,row]; rfl
    · simp only [pure_bind,Source.Declaration.parseProcedure,row,Source.Declaration.readSignature] at made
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

/-- A generated code column uses its qualified table name. -/
@[inline] def workerName (d : Source.Declaration) (name : String) : Result ProcedureName := do
  if d.words.head? == some "table" then return ⟨← Syntax.RawProc.tableName d.isColumn name,[],[]⟩
  declaredProc name

/-- A worker with an exclusive child window can have a new linked name.
    Only the lexical expansion can supply its original declaration. -/
def projection? (catalog : Catalog) (q : Proc) : Option Slices.Projection := do
  guard (!q.childWindows.isEmpty)
  let (_,layouts) ← (catalog.scope q.origin q.name).toOption
  (← layouts.children.get.toOption)[q.name]?

def identifies (catalog : Catalog) (q : Proc) (name : String) : Option Slices.Projection → Bool
  | none => catalog.tables.names.locals[(q.origin,name)]? == some q.name
  | some b => b.original?.any fun d => d.origin == q.origin && d.name == name

/-- Both declarations use the same worker identity and type parameters.
    Any logical take in a shared interface uses the implementation's slot name. -/
abbrev Linked (catalog : Catalog) (q : Proc) (p : Source.Procedure) (key : ProcedureName) :=
  identifies catalog q key.name (projection? catalog q) ∧ key.params = q.params ∧
    p.frame.logical.map (·.consumed.names) = q.takenInputs?

/-- The captured header belongs to the linked worker's file and site. -/
def Retained (catalog : Catalog) (q : CheckedProc) (s : Frame.Source) : Prop :=
  ∃ ms m d p, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧ d ∈ m.declarations ∧
    d.header.location = q.decl.location ∧ header d (catalog.implementation q.decl) = .ok p ∧
    ∃ key, workerName d p.name = .ok key ∧ Linked catalog q.decl p key ∧
      frame catalog q.decl.name m d p key.params (projection? catalog q.decl) = .ok s

/-- The expanded frame alone cannot detect a stale source header. -/
def originalPortsAgree (s : Frame.Source) :=
  (s.slice?.bind (·.original?)).all fun d =>
    decide (({s with slice? := none} : Frame.Source).ports.toOption = some (d.args.map (Frame.Port.ofSlot d)))

structure Certificate (catalog : Catalog) (q : CheckedProc) where
  source : Frame.Source
  retained : Retained catalog q source
  contract : Frame.Contract source q
  original : originalPortsAgree source

/-- Expanding the identified header gives the checked entry and both exit masks. -/
theorem Certificate.ports (cert : Certificate catalog q) :
    ∃ s, Retained catalog q s ∧ s.ports = .ok (q.decl.args.map (Frame.Port.ofSlot q.decl)) :=
  ⟨cert.source,cert.retained,by rw [cert.contract.parsed,cert.contract.same]⟩

private theorem frame_inputs (ready : frame catalog worker m d p params slice? = .ok s) :
    ∃ layouts, catalog.scope (m.file.getD "") worker = .ok (s.environment,layouts) ∧
      s.inheritedProgress = layouts.inherited.contains worker ∧
      s.slice? = slice? ∧ s.declaration = {d with procedure := some p} := by
  unfold frame at ready
  obtain ⟨⟨env,layout⟩,lookup,made⟩ := Result.bind_ok ready
  dsimp only at made
  obtain ⟨sig,_,made⟩ := Result.bind_ok made
  rw [← Except.ok.inj made]
  exact ⟨layout,lookup,rfl,rfl,rfl⟩

/-- No names or inherited promises are taken from checked instructions. -/
theorem Certificate.scope (cert : Certificate catalog q) :
    ∃ layouts, catalog.scope q.decl.origin q.decl.name = .ok (cert.source.environment,layouts) ∧
      cert.source.inheritedProgress = layouts.inherited.contains q.decl.name := by
  obtain ⟨_,_,_,_,_,_,file,_,_,_,_,_,_,ready⟩ := cert.retained
  obtain ⟨layout,lookup,promise,_⟩ := frame_inputs ready
  rw [file] at lookup
  exact ⟨layout,lookup,promise⟩

/-- Attaching a frame preserves the original declaration, including the file grants. -/
theorem Certificate.site (cert : Certificate catalog q) :
    ∃ ms m d p, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧
      cert.source.declaration = {d with procedure := some p} := by
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,_,_,_,_,ready⟩ := cert.retained
  obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
  exact ⟨ms,m,d,p,read,mem,file,decl,site,attached⟩

/-- A retained child window identifies the authored procedure before
    expansion. A synthetic adapter cannot supply this evidence. -/
theorem Certificate.projected (cert : Certificate catalog q) (projected : cert.source.slice? = some b) :
    projection? catalog q.decl = some b ∧ ∃ d p key original,
      cert.source.declaration = {d with procedure := some p} ∧
      header d (catalog.implementation q.decl) = .ok p ∧ workerName d p.name = .ok key ∧
      b.original? = some original ∧ original.origin = q.decl.origin ∧ original.name = key.name ∧
      ({cert.source with slice? := none} : Frame.Source).ports.toOption =
        some (original.args.map (Frame.Port.ofSlot original)) := by
  obtain ⟨_,_,d,p,_,_,_,_,_,parsed,key,named,linked,ready⟩ := cert.retained
  obtain ⟨_,_,_,slice,attached⟩ := frame_inputs ready
  have picked := slice.symm.trans projected
  have hit := linked.1
  rw [picked] at hit
  cases found : b.original? with
  | none => simp [identifies,found] at hit
  | some original =>
    simp [identifies,found] at hit
    refine ⟨picked,d,p,key,original,attached,parsed,named,rfl,hit.1,hit.2,?_⟩
    simpa [originalPortsAgree,projected,found] using cert.original

/-- A labelled body without its own signature must bind a shared declaration.
    Its logical takes name the same input slots as the checked implementation. -/
theorem Certificate.implementation (cert : Certificate catalog q)
    (h : shared cert.source.declaration.words) :
    ∃ sig, catalog.implementation q.decl cert.source.declaration.words = some sig ∧
      sig.logical.map (·.consumed.names) = q.decl.takenInputs? := by
  obtain ⟨_,_,d,p,_,_,_,_,_,parsed,_,_,roles,ready⟩ := cert.retained
  obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
  rw [attached] at h ⊢
  change shared d.words at h
  refine ⟨p.frame,?_,roles.2.2⟩
  change catalog.implementation q.decl d.words = some p.frame
  have shape := h
  unfold shared at shape
  split at shape <;> try contradiction
  rename_i n attrs row
  rw [row] at h ⊢
  cases bound : catalog.implementation q.decl ("proc" :: n :: attrs) <;>
    simp [header,row,h,bound,pure,Except.pure,throw] at parsed <;> cases parsed <;> rfl

def certify? (catalog : Catalog) (q : CheckedProc) : Option (Result (Certificate catalog q)) := do
  let ⟨ms,read⟩ ← (Result.attach catalog.tables.modules.get).toOption
  let child := projection? catalog q.decl
  ms.attach.findSome? fun ⟨m,mem⟩ => do
    if file : m.file = some q.decl.origin then
      m.declarations.attach.findSome? fun ⟨d,decl⟩ => do
        if site : d.header.location = q.decl.location then
          let ⟨name,spelled⟩ ← d.words[1]?.attach
          let ⟨key,named⟩ ← (Result.attach (workerName d name)).toOption
          if target : identifies catalog q.decl key.name child then
            let ⟨p,parsed⟩ ← (Result.attach (header d (catalog.implementation q.decl))).toOption
            if roles : key.params = q.decl.params ∧ p.frame.logical.map (·.consumed.names) = q.decl.takenInputs? then
              return do
                let ⟨s,ready⟩ ← Result.attach (frame catalog q.decl.name m d p key.params child)
                let c ← Frame.contract s q
                have same : p.name = name := Option.some.inj ((header_name parsed).symm.trans spelled)
                if orig : originalPortsAgree s then
                  return ⟨s,⟨ms,m,d,p,read,mem,file,decl,site,parsed,key,same.symm ▸ named,⟨target,roles⟩,ready⟩,c,orig⟩
                throw "source and exclusive worker slots differ before expansion"
            else none
          else none
        else none
    else none

end Vive.Compiler.Correspondence.Physical
