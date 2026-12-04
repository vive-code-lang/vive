-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Translation

/-! Express invocation assumptions in terms of the roles and native
    declarations of the captured text. A complete rekeying of the selected
    graph transports typed inputs and provider promises in both directions. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference
open FrameOccupancy.Composition (Inputs)
variable {oracle : Provider.Oracle σ}

def Meaning.accepts (src : Meaning) (name : String) (args : Slots) (oracle : Provider.Oracle σ) :=
  ∃ a, src.suppliers.findProc? name = some a ∧ Inputs src.suppliers.records a.decl args ∧
    Provider.Supplies src.suppliers oracle (Typed.Reply src.suppliers.records)

def Text.accepts (t : Text) (name : String) (args : Slots) (oracle : Provider.Oracle σ) :=
  ∃ src, t.read name = .ok src ∧ src.accepts name args oracle

private theorem roles (same : Covers p q) (hit : p.findProc? n = some a) :
    ∃ b, q.findProc? n = some b ∧ Link.SameFrame a.decl b.decl ∧ a.decl.nativeLeaf = b.decl.nativeLeaf := by
  obtain ⟨b,found,leaf,⟨c⟩⟩ := same hit
  obtain ⟨_,_,first,last,pair⟩ := c.lookup n c.rootMem
  cases Option.some.inj (hit.symm.trans first)
  cases Option.some.inj (found.symm.trans last)
  exact ⟨b,found,pair.header.1,leaf⟩

private theorem provides (same : Covers p q) (records : p.records = q.records)
    (ok : Provider.Supplies q oracle (Typed.Reply q.records)) :
    Provider.Supplies p oracle (Typed.Reply p.records) := by
  intro name proc leaf found native args mem host out next answer
  have chosen : p.findProc? name = some proc := by simpa using Provider.resolved found
  obtain ⟨b,hit,pair,id_⟩ := roles same chosen
  rw [records]
  exact pair.reply id_ (ok name b leaf (by simp only [Machine.findProc,hit]) (id_.symm.trans native) args mem host out next answer)

private def AllNames (c : Link.Certificate p q rename n mode) :=
  let targets := c.names.map rename
  ∀ name ∈ q.procs.map (·.decl.name), name ∈ targets

private instance : Decidable (AllNames c) := by unfold AllNames; infer_instance

private theorem supplies (c : Link.Certificate p q rename n mode) (all : AllNames c) (records : p.records = q.records)
    (ok : Provider.Supplies p oracle (Typed.Reply p.records)) :
    Provider.Supplies q oracle (Typed.Reply q.records) := by
  intro name proc leaf found native args mem host out next answer
  have chosen := Provider.resolved found
  have included : name ∈ q.procs.map (·.decl.name) :=
    List.mem_map.mpr ⟨proc,List.mem_of_find?_eq_some chosen,by simpa using List.find?_some chosen⟩
  obtain ⟨old,known,rfl⟩ := List.mem_map.mp (all name included)
  obtain ⟨a,_,first,last,pair⟩ := c.valid.pair known
  rw [Checked.findProc?_eq,chosen] at last
  cases Option.some.inj last
  rw [←records]
  exact pair.2.2.2.1.symm.reply pair.2.1.symm (ok old a leaf (by simp only [Machine.findProc,first])
    (pair.2.1.trans native) args mem host out next answer)

structure Roles (c : Verified src g name target) : Prop where
  records : src.suppliers.records = c.labels.workers.records
  names : AllNames c.link

def Verified.roles (c : Verified src g name target) : Result (PLift (Roles c)) := do
  if records : src.suppliers.records = c.labels.workers.records then
    if names : AllNames c.link then return ⟨⟨records,names⟩⟩
    throw "a deployed procedure is absent from the original text"
  throw "declared record shapes differ"

theorem Roles.accepts {c : Verified src g name target} (same : Roles c) :
    src.accepts name args oracle ↔ Inputs g.records c.worker.decl args ∧ Provider.Supplies g oracle (Typed.Reply g.records) := by
  obtain ⟨a,hit,first,_⟩ := roles c.coupled.2 c.entry
  have last := c.link.frame c.entry c.deployed
  have eq := same.records.trans c.records
  constructor
  · rintro ⟨_,found,input,provided⟩
    cases Option.some.inj (hit.symm.trans found)
    rw [eq] at input
    exact ⟨last.symm.inputs (first.inputs input),supplies c.link same.names c.records (provides c.coupled.2 same.records.symm provided)⟩
  · rintro ⟨input,provided⟩
    rw [←eq] at input
    exact ⟨a,hit,first.symm.inputs (last.inputs input),provides c.coupled.1 same.records (Link.supplies c.linked c.records provided)⟩

theorem Certificate.accepts_iff (c : Certificate t compiled name target) (same : Roles c.verified) :
    t.accepts name args oracle ↔ c.accepts args oracle := by
  simpa [Text.accepts,c.read,Translation.accepts] using same.accepts (args := args) (oracle := oracle)

end ViveProofs.Expressions.Resources
