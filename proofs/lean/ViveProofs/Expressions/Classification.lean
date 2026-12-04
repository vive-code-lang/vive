-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Predictions

/-! A table identifies the exact observation on every declared
    input of a pure worker. Inspecting its rows yields either
    strong normalization or a particular admissible packet that
    diverges in both the source and the selected worker. -/
namespace ViveProofs.Expressions.Classification
open Vive.Core Vive.Compiler.Correspondence Lexical
open Termination.Replay
open Region.Reference (World)
open Borrowed (Actuals)

open Convergence (Ranked)
variable {α : Type} {src : Result Borrowed.Program} {name target : String} {xs : Actuals} {enabled nominal : Bool}
    {meaning : α → Borrowed.Program} {t : Result α} {built : Result Checked} {fmt : α → Encoding}
    {oracle : Reference.Provider.Oracle σ}

structure Complete (src : Result Borrowed.Program) (name : String) where
  program : Borrowed.Program
  parsed : src = .ok program
  table : Table program name

def classify (source : Result Borrowed.Program) (name : String) (depth visits packets : Nat) : Option (Complete source name) :=
  match source with
  | .error _ => none
  | .ok p => (check p name depth visits packets).map (fun t => ⟨p,rfl,t⟩)

theorem Complete.predicts (spec : Complete src name) (h : (args,out) ∈ spec.table.cases_) :
    Predicts src name (inputs args) out :=
  ⟨_,spec.parsed,spec.table.valid h,spec.table.sound _ h⟩

theorem Complete.covers (spec : Complete src name) :
    Execution.Accepted src name xs true ↔ ∃ ws out, xs = inputs ws ∧ (ws,out) ∈ spec.table.cases_ := by
  constructor
  · rintro ⟨p,d,read,entry,args,valid⟩
    cases Except.ok.inj (spec.parsed.symm.trans read)
    exact spec.table.lookup ⟨d,entry,args,valid rfl⟩
  · rintro ⟨ws,out,rfl,h⟩
    exact (spec.predicts h).accepted

def Complete.reports (spec : Complete src name) (xs : Actuals) (world : World σ) (obs : Protocol.Observation σ) :=
  ∃ ws out, xs = inputs ws ∧ (ws,out) ∈ spec.table.cases_ ∧ obs = observation out world

theorem Complete.source (spec : Complete src name) (declared : Execution.Accepted src name xs true) :
    Protocol.source src name enabled policy oracle xs w obs ↔ spec.reports xs w obs := by
  constructor
  · intro h
    obtain ⟨ws,out,rfl,row⟩ := spec.covers.mp declared
    exact ⟨ws,out,rfl,row,(spec.predicts row).source.mp h⟩
  · rintro ⟨ws,out,rfl,row,h⟩
    exact (spec.predicts row).source.mpr h

theorem Complete.compiled (spec : Complete (t.map meaning) name)
    (c : Views.Translation meaning t built name target enabled nominal fmt) (valid : Execution.Accepted (t.map meaning) name xs true)
    (native : enabled → HostFrame.conforms c.graph oracle) :
    Protocol.deployed built target (fmt c.front) policy oracle xs w obs ↔ spec.reports xs w obs := by
  obtain ⟨ws,out,rfl,row⟩ := spec.covers.mp valid
  exact (Protocol.compiled_iff c (spec.predicts row).accepted native).symm.trans (spec.source valid)

structure Counterexample (src : Result Borrowed.Program) (name : String) where
  args : Packet
  verified : Predicts src name (inputs args) .infinite

theorem Counterexample.source (w : Counterexample src name) :
    Protocol.source src name enabled policy oracle (inputs w.args) world .diverges :=
  w.verified.source.mpr rfl

theorem Counterexample.compiled (w : Counterexample (t.map meaning) name)
    (c : Views.Translation meaning t built name target enabled nominal fmt) (host : enabled → HostFrame.conforms c.graph oracle) :
    Protocol.deployed built target (fmt c.front) policy oracle (inputs w.args) world obs ↔ obs = .diverges :=
  w.verified.compiled c host

theorem Counterexample.refuted (w : Counterexample src name) : ¬Ranked src name := by
  obtain ⟨p,src_,_,loop_⟩ := w.verified
  rintro ⟨q,h,settled⟩
  cases Except.ok.inj (src_.symm.trans h)
  exact settled.no_infinite (endless (m := ({} : Reference.Memory)) (isolates p p.grant .closed) loop_)

abbrev Verdict (src : Result Borrowed.Program) (name : String) := PLift (Ranked src name) ⊕ Counterexample src name

def Complete.assess (s : Complete src name) : Verdict src name :=
  match s.table.assess with
  | .inl r => .inl ⟨s.program,s.parsed,r.down⟩
  | .inr w => .inr ⟨w.args,s.program,s.parsed,w.fits,w.loop_⟩

def assess (source : Result Borrowed.Program) (name : String) (depth effort : Nat) : Result (Verdict source name) :=
  match Convergence.certify source name depth with
  | .ok rank => .ok (.inl rank)
  | .error reason => (classify source name depth effort effort).elim (.error reason) (fun t => .ok t.assess)

end ViveProofs.Expressions.Classification
