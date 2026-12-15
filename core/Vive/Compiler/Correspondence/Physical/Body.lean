-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Physical
import Vive.Compiler.Correspondence.Sources.Readers
import Vive.Compiler.Correspondence.Tables.Reader
import Vive.Compiler.Correspondence.Control

/-! Interpret the labelled rows or byte loop identified by a physical header certificate. -/
namespace Vive.Compiler.Correspondence.Physical
open Core

/-- Restore the private target of each granted operand before stripping
    a locals row or expanding a compound instruction. -/
private def issued (lookup : String → Option String → Option String) (d : Source.Declaration) : Result Source.Declaration := do
  let mut body := d.body
  for (i,files) in d.callSites do
    let some line := d.body[i]? | throw "missing issued source row"
    let bind : String → StateT Nat (Except String) String := fun n => do
      let k ← get
      set (k+1)
      let some file := files[k]?.join | return n
      let some worker := lookup n (some file) | throw s!"missing issued worker '{n}'"
      return Source.Targets.bound worker
    let (content,_) ← (Source.Targets.mapInstruction line.content bind).run 0
    body := body.set! i {line with content}
  return {d with body}

def labelled {owner : Publisher} (cert : Certificate owner q) (input : Checked)
    (scope : Frame.LinkedScope input := ⟨_,rfl⟩) (symbol := q.decl.name) (types : List Ty := []) : Result Frame.Script := do
  let s := cert.source.specialize types
  let d := s.declaration
  unless d.words.head? == some "proc" do throw Catalog.missingBody
  let (_,layouts) ← owner.scope q.decl.origin
  let children ← layouts.children.get
  -- An adapter can replay the original declaration. A synthetic worker
  -- without any source rows cannot supply a replacement body.
  let slice? := children[q.decl.name]?.filter (·.original?.isSome)
  let site := Definitions.Caller.mk q.decl.origin (d.issuedIn q.decl.origin) q.decl.linkageOrigin
  let source := slice?.elim (.member site) (SourceLookup.projected q.decl.origin)
  let lookup := (source.inModule (owner.module? q.decl.origin)).worker owner.tables.names
  let rows := Frame.labelled (← issued lookup d)
  let resolve := fun n => Source.Targets.bound? n <|> lookup n none
  let fields := if layouts.fields.isEmpty then [] else ByteFields.visible layouts.fields s.environment.calls.nominals.bindings.toList
  Frame.scriptFrom {s with resolve,byteFields := fields,slice?} input symbol q.decl.origin
    rows.locals rows.lines {} (scope := scope) (physical := true)

def mapper (owner : Publisher) (q : Proc) (d : Source.Declaration) (n : String) : Option String :=
  let file := q.origin
  let issuer := d.callSites.back?.bind fun (_,files) => files[0]?.join
  let site := SourceLookup.member ⟨file,d.issuedIn file,q.linkageOrigin⟩
  site.worker owner.tables.names n issuer

/-- Interpret the canonical byte loop with the mapper selected at its declaration.
    Resolve its operands against the linked declarations and methods. -/
def loop (cert : Certificate owner q) (input : Checked) (spec : MapSpec) (target : String)
    (scope : Frame.LinkedScope input := ⟨_,rfl⟩) (symbol := q.decl.name) : Result Frame.Script :=
  let d := cert.source.declaration
  let file := q.decl.origin
  let p := spec.elaborate symbol file d.header.location d.isPrivate
  let body := p.body.map fun l => if l.words.head? == some "call" then
    {Check.retargetWorker target l with resolvedCall := some []} else l
  let p := {p with body,deadlockFree := cert.source.deadlockFree}
  Frame.scriptOf {records := input.records,procs := scope.val.procs} input.methods p file (scope := scope.val)

def mapCommands (cert : Certificate owner q) (input : Checked)
    (scope : Frame.LinkedScope input) (symbol := q.decl.name) : Result Frame.Script := do
  let d := cert.source.declaration
  let "map" :: args := d.words | throw "expected a byte map"
  let h ← Syntax.MapHeader.parse args
  let spec ← h.spec d.isPrivate
  let some n := mapper owner q.decl d h.mapper | throw "missing lexical mapper"
  loop cert input spec n scope symbol

def commands (cert : Certificate owner q) (input : Checked) (scope : Frame.LinkedScope input := ⟨_,rfl⟩)
    (symbol := q.decl.name) (types : List Ty := []) :=
  if cert.source.declaration.words.head? = some "map" then mapCommands cert input scope symbol
  else labelled cert input scope symbol types

abbrev Translation (cert : Certificate owner q) (ctx : Selection.Context) (graph : Checked)
    (target : CheckedProc := q) (types : List Ty := []) :=
  Frame.Expansion (commands cert ctx.linked (symbol := target.decl.name) (types := types)) ctx graph target

def translate (cert : Certificate owner q) (ctx : Selection.Context) (graph : Checked)
    (bindings : Frame.Bindings ctx.linked graph) (target : CheckedProc := q) (types : List Ty := []) :
    Result (Translation cert ctx graph target types) := do
  let b ← Frame.certifyCommands ctx graph target (commands cert ctx.linked bindings.scope target.decl.name types) bindings
  return by rw [bindings.unique] at b; exact b.body

structure Body (cert : Certificate owner original) (ctx : Selection.Context) (graph : Checked)
    (q : CheckedProc := original) (types : List Ty := []) where
  expansion : Translation cert ctx graph q types
  forward : Alignment.Certificate (Frame.withEntry graph expansion.proc) graph q.decl.name
  backward : Alignment.Certificate graph (Frame.withEntry graph expansion.proc) q.decl.name

def body (cert : Certificate owner q) (ctx : Selection.Context) (graph : Checked)
    (bindings : Frame.Bindings ctx.linked graph := {}) : Result (Body cert ctx graph) := do
  let t ← translate cert ctx graph bindings
  let interpreted := Frame.withEntry graph t.proc
  return ⟨t, ← Alignment.certify interpreted graph q.decl.name, ← Alignment.certify graph interpreted q.decl.name⟩

/-- The interpreted instructions are the rows of a retained raw declaration. -/
theorem Translation.rows {cert : Certificate owner q} (t : Translation cert ctx graph worker types)
    (raw : cert.source.declaration.words.head? = some "proc") :
    ∃ ms m d, owner.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧ d.words.head? = some "proc" ∧
      cert.source.declaration.body = d.body ∧ cert.source.declaration.callSites = d.callSites ∧
      labelled cert ctx.linked (symbol := worker.decl.name) (types := types) = .ok t.script := by
  have made := t.parsed
  simp [commands,raw] at made
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,_,attached⟩ := cert.site
  rw [attached] at raw ⊢
  exact ⟨ms,m,d,read,mem,file,decl,site,raw,rfl,rfl,made⟩

/-- The declaration determines the layouts, order, capture and delegated call. -/
theorem Translation.mapping {cert : Certificate owner q} (t : Translation cert ctx graph worker types)
    (mapped : cert.source.declaration.words.head? = some "map") :
    ∃ ms m d args h spec target, owner.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧ d.words = "map" :: args ∧
      Syntax.MapHeader.parse args = .ok h ∧ h.spec d.isPrivate = .ok spec ∧ mapper owner q.decl d h.mapper = some target ∧
      loop cert ctx.linked spec target (symbol := worker.decl.name) = .ok t.script := by
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,_,attached⟩ := cert.site
  have made := t.parsed
  generalize t.script = script at made ⊢
  simp only [commands,mapped,↓reduceIte] at made
  unfold mapCommands at made
  dsimp only at made
  split at made
  · rename_i args equal
    obtain ⟨h,parse,made⟩ := Result.bind_ok made
    obtain ⟨spec,layout,made⟩ := Result.bind_ok made
    split at made
    · rename_i target found
      rw [attached] at equal layout found
      exact ⟨ms,m,d,args,h,spec,target,read,mem,file,decl,site,equal,parse,layout,found,made⟩
    · cases made
  · cases made

theorem Body.run {cert : Certificate owner original} (b : Body cert ctx graph q types)
    (target : graph.findProc? q.decl.name = some q) :
    Link.SameRuns (Frame.withEntry graph b.expansion.proc) graph b.expansion.proc q policy oracle args m before out after observed :=
  b.expansion.run b.forward b.backward target

/-- Select the physical declaration before renaming or specializing its worker. -/
structure Instance (catalog : Catalog) (ctx : Selection.Context) (q : CheckedProc) where
  key : ProcInstance
  instance_ : Selection.instanceOf ctx.named q.decl.name = some key
  original : CheckedProc
  linked : ctx.linked.findProc? key.name = some original
  captured : (catalog.publisher original.decl.name).captured original.decl.origin
  cert : Certificate (catalog.publisher original.decl.name) original

/-- A failed interpretation of a retained declaration cannot use an archive. -/
def select? (catalog : Catalog) (ctx : Selection.Context) (q : CheckedProc) :
    Option (Result (Instance catalog ctx q)) := do
  guard q.decl.nativeLeaf.isNone
  let ⟨i,inst⟩ ← (Selection.instanceOf ctx.named q.decl.name).attach
  let ⟨original,found⟩ ← (ctx.linked.findProc? i.name).attach
  let owner := catalog.publisher original.decl.name
  if captured : owner.captured original.decl.origin then
    let read ← certify? catalog original
    return read.map fun c => ⟨i,inst,original,found,captured,c⟩
  else none

/-- Check the decoded image cached for this exact physical declaration. -/
def Certificate.lookup (c : Certificate owner q) (worker : CheckedProc) :
    Result (Tables.Certificate c.source.declaration worker) := do
  let some ⟨t,hit⟩ := owner.tables.index.get[q.decl.name]?.attach | throw "missing resolved table declaration"
  let checked ← Tables.check t worker
  have image : Tables.image c.source.declaration = Tables.image t.raw := by
    rw [c.payload t hit]
    rfl
  return ⟨checked.lookup,checked.frame,image.trans checked.table⟩

/-- An interpreted instruction body or a table with a checked lookup rule. -/
inductive Interpretation (w : Instance catalog ctx q) (graph : Checked) : CheckedProc → Prop where
  | commands (header : Frame.Contract (w.cert.source.specialize w.key.types) q)
      (t : Translation w.cert ctx graph q w.key.types) : Interpretation w graph t.proc
  | table (kind : w.cert.source.declaration.words.head? = some "table")
      (entry : Tables.Certificate w.cert.source.declaration q) :
      Interpretation w graph q

theorem Interpretation.name {w : Instance catalog ctx q} (s : Interpretation w graph proc) : proc.decl.name = q.decl.name := by
  cases s with
  | commands _ t => exact t.name
  | table => rfl

def Instance.interpret (w : Instance catalog ctx q) (graph : Checked)
    (bindings : Thunk (Frame.Bindings ctx.linked graph)) : Result {proc // Interpretation w graph proc} := do
  if kind : w.cert.source.declaration.words.head? = some "table" then
    let item ← w.cert.lookup q
    return ⟨q,.table kind item⟩
  let header ← Frame.contract (w.cert.source.specialize w.key.types) q
  let t ← translate w.cert ctx graph bindings.get q w.key.types
  return ⟨t.proc,.commands header t⟩

end Vive.Compiler.Correspondence.Physical
