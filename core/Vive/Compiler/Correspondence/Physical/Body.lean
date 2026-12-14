-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Physical
import Vive.Compiler.Correspondence.Sources.Readers
import Vive.Compiler.Correspondence.Control

/-! Interpret the labelled rows identified by a physical header certificate. -/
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

def commands {catalog : Catalog} (cert : Certificate catalog q) (input : Checked) : Result Frame.Script := do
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
    rows.locals rows.lines {} (physical := true)

structure Body (cert : Certificate catalog q) (ctx : Selection.Context) (graph : Checked) where
  expansion : Frame.Expansion (commands cert ctx.linked) ctx graph q
  forward : Alignment.Certificate (Frame.withEntry graph expansion.proc) graph q.decl.name
  backward : Alignment.Certificate graph (Frame.withEntry graph expansion.proc) q.decl.name

def body (cert : Certificate catalog q) (ctx : Selection.Context) (graph : Checked) :
    Result (Body cert ctx graph) := do
  let t := (← Frame.certifyCommands ctx graph q (commands cert ctx.linked)).body
  let interpreted := Frame.withEntry graph t.proc
  return ⟨t, ← Alignment.certify interpreted graph q.decl.name, ← Alignment.certify graph interpreted q.decl.name⟩

/-- The interpreted instructions are the rows of a retained raw declaration. -/
theorem Body.rows {cert : Certificate catalog q} (b : Body cert ctx graph) :
    ∃ ms m d, catalog.tables.modules.get = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧
      d ∈ m.declarations ∧ d.header.location = q.decl.location ∧ d.words.head? = some "proc" ∧
      cert.source.declaration.body = d.body := by
  have raw : cert.source.declaration.words.head? = some "proc" := by
    by_cases h : cert.source.declaration.words.head? = some "proc"
    · exact h
    have done := b.expansion.parsed
    simp [commands,h] at done
    cases done
  obtain ⟨ms,m,d,p,read,mem,file,decl,site,_,_,_,_,ready⟩ := cert.retained
  unfold frame at ready
  obtain ⟨⟨env,layouts⟩,_,made⟩ := Result.bind_ok ready
  dsimp only at made
  obtain ⟨sig,_,made⟩ := Result.bind_ok made
  rw [← Except.ok.inj made] at raw ⊢
  exact ⟨ms,m,d,read,mem,file,decl,site,raw,rfl⟩

open Reference Reference.Machine in
theorem Body.run {cert : Certificate catalog q} (b : Body cert ctx graph)
    (target : graph.findProc? q.decl.name = some q) :
    (∃ result, Provider.Execution (Frame.withEntry graph b.expansion.proc) policy oracle
      (Machine.frame b.expansion.proc args) [] m before result out after ∧ Link.outcome result = observed) ↔
    (∃ result, Provider.Execution graph policy oracle
      (Machine.frame q args) [] m before result out after ∧ Link.outcome result = observed) :=
  b.expansion.run b.forward b.backward target

end Vive.Compiler.Correspondence.Physical
