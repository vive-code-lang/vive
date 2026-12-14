-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Physical
import Vive.Compiler.Correspondence.Sources.Readers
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

def labelled {catalog : Catalog} (cert : Certificate catalog q) (input : Checked)
    (scope : Frame.LinkedScope input := ⟨_,rfl⟩) : Result Frame.Script := do
  let s := cert.source
  let d := s.declaration
  unless d.words.head? == some "proc" do throw Catalog.missingBody
  let (_,layouts) ← catalog.scope q.decl.origin q.decl.name
  let children ← layouts.children.get
  -- An adapter can replay the original declaration. A synthetic worker
  -- without any source rows cannot supply a replacement body.
  let slice? := children[q.decl.name]?.filter (·.original?.isSome)
  let site := Definitions.Caller.mk q.decl.origin (d.issuedIn q.decl.origin) q.decl.linkageOrigin
  let source := slice?.elim (.member site) (SourceLookup.projected q.decl.origin)
  let lookup := source.worker catalog.tables.names
  let rows := Frame.labelled (← issued lookup d)
  let resolve := fun n => Source.Targets.bound? n <|> lookup n none
  let fields := if layouts.fields.isEmpty then [] else ByteFields.visible layouts.fields s.environment.calls.nominals.bindings.toList
  Frame.scriptFrom {s with resolve,byteFields := fields,slice?} input q.decl.name q.decl.origin
    rows.locals rows.lines {} (scope := scope) (physical := true)

def mapper (catalog : Catalog) (q : Proc) (d : Source.Declaration) (n : String) : Option String :=
  let file := q.origin
  let issuer := d.callSites.back?.bind fun (_,files) => files[0]?.join
  let site := SourceLookup.member ⟨file,d.issuedIn file,q.linkageOrigin⟩
  site.worker catalog.tables.names n issuer

/-- Interpret the canonical byte loop with the mapper selected at its declaration.
    Resolve its operands against the linked declarations and methods. -/
def loop (cert : Certificate catalog q) (input : Checked) (spec : MapSpec) (target : String)
    (scope : Frame.LinkedScope input := ⟨_,rfl⟩) : Result Frame.Script :=
  let d := cert.source.declaration
  let file := q.decl.origin
  let p := spec.elaborate q.decl.name file d.header.location d.isPrivate
  let body := p.body.map fun l => if l.words.head? == some "call" then
    {Check.retargetWorker target l with resolvedCall := some []} else l
  let p := {p with body,deadlockFree := cert.source.deadlockFree}
  Frame.scriptOf {records := input.records,procs := scope.val.procs} input.methods p file (scope := scope.val)

def mapCommands (cert : Certificate catalog q) (input : Checked)
    (scope : Frame.LinkedScope input) : Result Frame.Script := do
  let d := cert.source.declaration
  let "map" :: args := d.words | throw "expected a byte map"
  let h ← Syntax.MapHeader.parse args
  let spec ← h.spec d.isPrivate
  let some n := mapper catalog q.decl d h.mapper | throw "missing lexical mapper"
  loop cert input spec n scope

def commands (cert : Certificate catalog q) (input : Checked) (scope : Frame.LinkedScope input := ⟨_,rfl⟩) :=
  if cert.source.declaration.words.head? = some "map" then mapCommands cert input scope else labelled cert input scope

structure Body (cert : Certificate catalog q) (ctx : Selection.Context) (graph : Checked) where
  expansion : Frame.Expansion (commands cert ctx.linked) ctx graph q
  forward : Alignment.Certificate (Frame.withEntry graph expansion.proc) graph q.decl.name
  backward : Alignment.Certificate graph (Frame.withEntry graph expansion.proc) q.decl.name

def body (cert : Certificate catalog q) (ctx : Selection.Context) (graph : Checked)
    (bindings : Frame.Bindings ctx.linked graph := {}) : Result (Body cert ctx graph) := do
  let b ← Frame.certifyCommands ctx graph q (commands cert ctx.linked bindings.scope) bindings
  let t : Frame.Expansion (commands cert ctx.linked) ctx graph q := by
    rw [bindings.unique] at b
    exact b.body
  let interpreted := Frame.withEntry graph t.proc
  return ⟨t, ← Alignment.certify interpreted graph q.decl.name, ← Alignment.certify graph interpreted q.decl.name⟩

/-- Attaching a frame preserves the original declaration, including the file grants. -/
theorem Certificate.site (cert : Certificate catalog q) :
    ∃ ms m d p, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧
      cert.source.declaration = {d with procedure := some p} := by
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,_,_,_,_,ready⟩ := cert.retained
  unfold frame at ready
  obtain ⟨⟨env,layouts⟩,_,made⟩ := Result.bind_ok ready
  dsimp only at made
  obtain ⟨sig,_,made⟩ := Result.bind_ok made
  rw [← Except.ok.inj made]
  exact ⟨ms,m,d,p,read,mem,file,decl,site,rfl⟩

/-- The interpreted instructions are the rows of a retained raw declaration. -/
theorem Body.rows {cert : Certificate catalog q} (b : Body cert ctx graph)
    (raw : cert.source.declaration.words.head? = some "proc") :
    ∃ ms m d, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧ d.words.head? = some "proc" ∧
      cert.source.declaration.body = d.body ∧ cert.source.declaration.callSites = d.callSites ∧
      labelled cert ctx.linked = .ok b.expansion.script := by
  have made := b.expansion.parsed
  simp [commands,raw] at made
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,attached⟩ := cert.site
  rw [attached] at raw ⊢
  exact ⟨ms,m,d,read,mem,file,decl,site,raw,rfl,rfl,made⟩

/-- The declaration determines the layouts, order, capture and delegated call. -/
theorem Body.mapping {cert : Certificate catalog q} (b : Body cert ctx graph)
    (mapped : cert.source.declaration.words.head? = some "map") :
    ∃ ms m d args h spec target, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧ d.words = "map" :: args ∧
      Syntax.MapHeader.parse args = .ok h ∧ h.spec d.isPrivate = .ok spec ∧ mapper catalog q.decl d h.mapper = some target ∧
      loop cert ctx.linked spec target = .ok b.expansion.script := by
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,attached⟩ := cert.site
  have made := b.expansion.parsed
  generalize b.expansion.script = script at made ⊢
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

open Reference Reference.Machine in
theorem Body.run {cert : Certificate catalog q} (b : Body cert ctx graph)
    (target : graph.findProc? q.decl.name = some q) :
    (∃ result, Provider.Execution (Frame.withEntry graph b.expansion.proc) policy oracle
      (Machine.frame b.expansion.proc args) [] m before result out after ∧ Link.outcome result = observed) ↔
    (∃ result, Provider.Execution graph policy oracle
      (Machine.frame q args) [] m before result out after ∧ Link.outcome result = observed) :=
  b.expansion.run b.forward b.backward target

end Vive.Compiler.Correspondence.Physical
