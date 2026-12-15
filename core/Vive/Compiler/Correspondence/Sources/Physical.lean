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
def frame (owner : Publisher) (worker : String) (m : Source.Module) (d : Source.Declaration)
    (p : Source.Procedure) (params : List String) (slice? : Option Slices.Projection := none) : Result Frame.Source := do
  let file := m.file.getD ""
  let (environment,layouts) ← owner.scope file
  let s : Frame.Source :=
    {signature := p.frame,params,declaration := {d with procedure := some p},
     environment,layouts := layouts.schemas,inheritedProgress := layouts.inherited.contains worker,
     imports := imports m, body := default}
  let expanded := if Frontend.Layouts.grouped p.frame || Frontend.Layouts.needsType p then
      layouts.signature file s else pure p.frame
  let types := params.foldl Surface.Frame.TypeNames.erase environment.calls.nominals
  return {s with signature := types.signature (← expanded),slice?}

/-- The marker distinguishes a labelled role body from a split
    implementation and a generated private method. -/
inductive HeaderSource where
  | explicit | role | shared | variant | zero (type : String)
  deriving DecidableEq

def sourceOf (d : Source.Declaration) : HeaderSource :=
  match d.words with
  | "proc" :: _ :: attrs =>
    if let some (ty,_) := d.emptyValue? then .zero ty
    else if d.header.words matches ["private","proc",_] then .variant
    else match attrs.dropWhile (fun a => a == "cold" || a == "deadlock_free") with
      | ["=","core"] => .role
      | [] => .shared
      | _ => .explicit
  | _ => .explicit

private theorem implicitHeader (h : sourceOf d ≠ .explicit) :
    ∃ n attrs, d.words = "proc" :: n :: attrs := by
  unfold sourceOf at h
  split at h
  · rename_i n attrs row
    exact ⟨n,attrs,row⟩
  · contradiction

def methodBinding (d row : Source.Declaration) : Bool :=
  match row.words with
  | ["bind",_,worker] => d.words[1]? == some worker && row.header.location == d.header.location
  | _ => false

/-- The worker name is lexical even when the calling convention is
    implicit. Labelled implementations inherit the interface signature. -/
def header (d : Source.Declaration) (implementation : List String → Option Source.Signature := fun _ => none) :
    Result Source.Procedure := do
  let kind :: name :: args := d.words | throw "missing worker name"
  let sig ← signature kind name args
  return ⟨name,sig,kind == "proc" && args.head? == some "cold"⟩
where
  place (name ty : String) (live := true) : Source.Field := .slot {name,type := some ty,live}
  signature (kind name : String) (args : List String) : Result Source.Signature := do
    let retained : Source.Exit := ⟨true,[]⟩
    match kind,args with
    | "proc",_ =>
      match sourceOf d with
      | .explicit => return (← d.parseProcedure).frame
      | .role | .variant =>
        let some proc := d.procedure | throw "missing typed procedure frame"
        return proc.frame
      | .shared =>
        let some sig := implementation d.words | throw "missing shared declaration"
        return sig
      | .zero ty =>
        return {entry := [place "result" ty false],ok := ⟨false,["result"]⟩,err := retained,
                logical := some {success := ["result"]}}
    | "table",[w] => do
      let _ ← Core.tableWidth w
      return {entry := [place "index" "word"],ok := retained,err := retained}
    | "map",_ => do
      let m ← Syntax.MapHeader.parse (name :: args)
      let views := if m.src == "inplace" then [place "plane" "mutbytes"]
        else [place "src" "bytes",place "dst" "mutbytes"]
      let context := m.capture.toList.map fun c => place "context" c.ty.spelling
      let entry := views ++ context ++ [place "out" "word" false]
      return {entry,ok := ⟨true,["out"]⟩,err := retained,spawn? := m.spawn?}
    | _,_ => throw "expected a physical procedure, byte map or literal table"

/-- Distinguish template expansions with the same file and location. -/
theorem header_name (made : header d implementation = .ok p) : d.words[1]? = some p.name := by
  unfold header at made
  split at made <;> try contradiction
  rename_i _ _ _ row
  obtain ⟨_,_,eq⟩ := Result.bind_ok made
  rw [← Except.ok.inj eq,row]; rfl

/-- A generated code column uses its qualified table name. -/
@[inline] def workerName (d : Source.Declaration) (name : String) : Result ProcedureName := do
  if d.words.head? == some "table" then return ⟨← Syntax.RawProc.tableName d.isColumn name,[],[]⟩
  declaredProc name

/-- A worker with an exclusive child window can have a new linked name.
    Only the lexical expansion can supply its original declaration. -/
def projection? (owner : Publisher) (q : Proc) : Option Slices.Projection := do
  guard (!q.childWindows.isEmpty)
  let (_,layouts) ← (owner.scope q.origin).toOption
  (← layouts.children.get.toOption)[q.name]?

def identifies (owner : Publisher) (q : Proc) (name : String) : Option Slices.Projection → Bool
  | none => owner.tables.names.locals[(q.origin,name)]? == some q.name
  | some b => b.original?.any fun d => d.origin == q.origin && d.name == name

/-- Both declarations use the same worker identity and type parameters.
    Any logical take in a shared interface uses the implementation's slot name. -/
abbrev Linked (owner : Publisher) (q : Proc) (p : Source.Procedure) (key : ProcedureName) :=
  identifies owner q key.name (projection? owner q) ∧ key.params = q.params ∧
    p.frame.logical.map (·.consumed.names) = q.takenInputs?

/-- The captured header belongs to the linked worker's file and site. -/
def Retained (owner : Publisher) (q : CheckedProc) (s : Frame.Source) : Prop :=
  ∃ ms m d p, owner.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧ d ∈ m.declarations ∧
    d.header.location = q.decl.location ∧ header d (owner.implementation q.decl) = .ok p ∧
    ∃ key, workerName d p.name = .ok key ∧ Linked owner q.decl p key ∧
      frame owner q.decl.name m d p key.params (projection? owner q.decl) = .ok s ∧
      (sourceOf d ≠ .variant ∨ m.declarations.any (methodBinding d))

/-- The expanded frame alone cannot detect a stale source header. -/
def originalPortsAgree (s : Frame.Source) :=
  (s.slice?.bind (·.original?)).all fun d =>
    decide (({s with slice? := none} : Frame.Source).ports.toOption = some (d.args.map (Frame.Port.ofSlot d)))

structure Certificate (owner : Publisher) (q : CheckedProc) where
  source : Frame.Source
  retained : Retained owner q source
  contract : Frame.Contract source q
  original : originalPortsAgree source
  payload : ∀ t, owner.tables.index.get[q.decl.name]? = some t →
    source.declaration = {t.raw with procedure := source.declaration.procedure}

/-- Expanding the identified header gives the checked entry and both exit masks. -/
theorem Certificate.ports (cert : Certificate owner q) :
    ∃ s, Retained owner q s ∧ s.ports = .ok (q.decl.args.map (Frame.Port.ofSlot q.decl)) :=
  ⟨cert.source,cert.retained,by rw [cert.contract.parsed,cert.contract.same]⟩

private theorem frame_inputs (ready : frame owner worker m d p params slice? = .ok s) :
    ∃ layouts, owner.scope (m.file.getD "") = .ok (s.environment,layouts) ∧
      s.inheritedProgress = layouts.inherited.contains worker ∧
      s.slice? = slice? ∧ s.declaration = {d with procedure := some p} := by
  unfold frame at ready
  obtain ⟨⟨env,layout⟩,lookup,made⟩ := Result.bind_ok ready
  dsimp only at made
  obtain ⟨sig,_,made⟩ := Result.bind_ok made
  rw [← Except.ok.inj made]
  exact ⟨layout,lookup,rfl,rfl,rfl⟩

/-- No names or inherited promises are taken from checked instructions. -/
theorem Certificate.scope (cert : Certificate owner q) :
    ∃ layouts, owner.scope q.decl.origin = .ok (cert.source.environment,layouts) ∧
      cert.source.inheritedProgress = layouts.inherited.contains q.decl.name := by
  obtain ⟨_,_,_,_,_,_,file,_,_,_,_,_,_,ready,_⟩ := cert.retained
  obtain ⟨layout,lookup,promise,_⟩ := frame_inputs ready
  rw [file] at lookup
  exact ⟨layout,lookup,promise⟩

/-- Attaching a frame preserves the original declaration, including the file grants. -/
theorem Certificate.site (cert : Certificate owner q) :
    ∃ ms m d p, owner.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧
      header d (owner.implementation q.decl) = .ok p ∧ cert.source.declaration = {d with procedure := some p} := by
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,parsed,_,_,_,ready,_⟩ := cert.retained
  obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
  exact ⟨ms,m,d,p,read,mem,file,decl,site,parsed,attached⟩

/-- A retained child window identifies the authored procedure before
    expansion. A synthetic adapter cannot supply this evidence. -/
theorem Certificate.projected (cert : Certificate owner q) (projected : cert.source.slice? = some b) :
    projection? owner q.decl = some b ∧ ∃ d p key original,
      cert.source.declaration = {d with procedure := some p} ∧
      header d (owner.implementation q.decl) = .ok p ∧ workerName d p.name = .ok key ∧
      b.original? = some original ∧ original.origin = q.decl.origin ∧ original.name = key.name ∧
      ({cert.source with slice? := none} : Frame.Source).ports.toOption =
        some (original.args.map (Frame.Port.ofSlot original)) := by
  obtain ⟨_,_,d,p,_,_,_,_,_,parsed,key,named,linked,ready,_⟩ := cert.retained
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

/-- A worker without its own signature must bind the frame at that site.
    Its logical takes name the same input slots as the checked implementation. -/
theorem Certificate.implementation (cert : Certificate owner q)
    (h : sourceOf cert.source.declaration = .shared) :
    ∃ sig, owner.implementation q.decl cert.source.declaration.words = some sig ∧
      sig.logical.map (·.consumed.names) = q.decl.takenInputs? := by
  obtain ⟨_,_,d,p,_,_,_,_,_,parsed,_,_,roles,ready,_⟩ := cert.retained
  obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
  rw [attached] at h ⊢
  change sourceOf d = .shared at h
  refine ⟨p.frame,?_,roles.2.2⟩
  change owner.implementation q.decl d.words = some p.frame
  obtain ⟨n,attrs,row⟩ := implicitHeader (d := d) (by simp [h])
  rw [row]
  cases bound : owner.implementation q.decl ("proc" :: n :: attrs) <;>
    simp [header,header.signature,row,h,bound,pure,Except.pure,throw] at parsed <;> cases parsed <;> rfl

/-- An authored Core binding retains its own role frame and its consumed inputs. -/
theorem Certificate.role (cert : Certificate owner q) (h : sourceOf cert.source.declaration = .role) :
    ∃ ms m d worker p, owner.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧ d.procedure = some worker ∧
      cert.source.declaration = {d with procedure := some p} ∧
      p.frame = worker.frame ∧ worker.frame.logical.map (·.consumed.names) = q.decl.takenInputs? := by
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,parsed,_,_,roles,ready,_⟩ := cert.retained
  obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
  rw [attached] at h
  change sourceOf d = .role at h
  obtain ⟨n,attrs,row⟩ := implicitHeader (d := d) (by simp [h])
  cases bound : d.procedure with
  | none =>
    simp [header,header.signature,row,h,bound,throw] at parsed
    cases parsed
  | some worker =>
    simp [header,header.signature,row,h,bound,pure,Except.pure] at parsed
    cases parsed
    exact ⟨ms,m,d,worker,_,read,mem,file,decl,site,bound,attached,rfl,roles.2.2⟩

/-- The generated method and its worker share a declaration site. -/
theorem Certificate.binding (cert : Certificate owner q) (generated : sourceOf cert.source.declaration = .variant) :
    ∃ ms m row, owner.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      row ∈ m.declarations ∧ methodBinding cert.source.declaration row := by
  obtain ⟨ms,m,d,p,read,mem,file,_,_,_,_,_,_,ready,bound⟩ := cert.retained
  obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
  rw [attached] at generated ⊢
  change sourceOf d = .variant at generated
  simp [generated] at bound
  obtain ⟨i,inside,hit⟩ := bound
  exact ⟨ms,m,m.declarations[i],read,mem,file,Array.getElem_mem inside,hit⟩

private def atSite? (owner : Publisher) (q : CheckedProc) (read : owner.tables.modules.get = .ok ms)
    (m : Source.Module) (mem : m ∈ ms) (file : m.file = some q.decl.origin)
    (d : Source.Declaration) (decl : d ∈ m.declarations)
    (sameRow : ∀ t, owner.tables.index.get[q.decl.name]? = some t → d = t.raw) :
    Option (Result (Certificate owner q)) := do
  if site : d.header.location = q.decl.location then
    let ⟨name,spelled⟩ ← d.words[1]?.attach
    let ⟨key,named⟩ ← (Result.attach (workerName d name)).toOption
    let child := projection? owner q.decl
    if target : identifies owner q.decl key.name child then
      guard (d.words.head?.any (["proc","map","table"].contains ·))
      return do
        let ⟨p,parsed⟩ ← Result.attach (header d (owner.implementation q.decl))
        if roles : key.params = q.decl.params ∧ p.frame.logical.map (·.consumed.names) = q.decl.takenInputs? then
          let ⟨s,ready⟩ ← Result.attach (frame owner q.decl.name m d p key.params child)
          let c ← Frame.contract s q
          have same : p.name = name := Option.some.inj ((header_name parsed).symm.trans spelled)
          if orig : originalPortsAgree s then
            if bound : sourceOf d ≠ .variant ∨ m.declarations.any (methodBinding d) then
              return ⟨s,⟨ms,m,d,p,read,mem,file,decl,site,parsed,key,same.symm ▸ named,⟨target,roles⟩,ready,bound⟩,c,orig,by
                intro t found
                obtain ⟨_,_,_,_,attached⟩ := frame_inputs ready
                rw [attached,sameRow t found]⟩
            throw "missing variant method binding at the generated procedure site"
          throw "source and exclusive worker slots differ before expansion"
        throw "source type parameters or consumed inputs differ"
    else none
  else none

def certify? (catalog : Catalog) (q : CheckedProc) :
    Option (Result (Certificate (catalog.publisher q.decl.name) q)) := do
  let owner := catalog.publisher q.decl.name
  let ⟨ms,read⟩ ← (Result.attach owner.tables.modules.get).toOption
  match hit : owner.tables.index.get[q.decl.name]? with
  | some t =>
    if file : t.owner.file = some q.decl.origin then
      have here : t.owner ∈ ms ∧ t.raw ∈ t.owner.declarations := by
        obtain ⟨_,ready,mem,decl⟩ := t.site
        cases Except.ok.inj (ready.symm.trans read)
        exact ⟨mem,decl⟩
      atSite? owner q read t.owner here.1 file t.raw here.2 (by simp [hit])
    else none
  | none =>
    -- Skip unrelated rows before allocating their full location strings.
    let number ← (q.decl.location.toSubstring.takeRightWhile Char.isDigit).toNat?
    ms.attach.findSome? fun ⟨m,mem⟩ =>
      if file : m.file = some q.decl.origin then
        m.declarations.attach.findSome? fun ⟨d,decl⟩ => do
          guard (d.header.number == number)
          atSite? owner q read m mem file d decl (by simp [hit])
      else none

end Vive.Compiler.Correspondence.Physical
