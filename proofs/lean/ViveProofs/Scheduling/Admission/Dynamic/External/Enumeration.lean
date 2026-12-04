-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Table
import ViveProofs.Scheduling.Admission.Dynamic.External.Unbounded
import ViveProofs.Scheduling.Admission.Dynamic.External.Errors

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Dynamic.Enumeration (scan Inventory Covers Stable Rows)
open Dynamic.History (pack packed marker sequence)

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Compatible xs poll) (fit : aligned c.workers.proc xs)
include c ok separated fit
variable (service : Supplies c.graph c.workers.names d poll)
include service

omit ok separated fit service in
theorem stored (out : Output σ) : (Invocation.mk (src.map meaning) name poll pol xs m h).response b r out ↔
    (source (meaning c.front) pol (settled poll)).produces name xs (m,b,h) out.1 (out.2.1,r,out.2.2) := by
  simp only [Invocation.response,c.origin,Except.ok.injEq,exists_eq_left']

section
variable (free : c.workers.Permutable xs poll)
omit fit service separated
include free

/-- Every listed response can be produced by the actual
    hosted scheduler, and the table covers every response
    across all timestamps and admission functions. -/
theorem all_outputs (service : Supplies c.graph c.workers.names d poll) (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows) :
    (v,n,k) ∈ rows.map Prod.snd ↔ Occurs compiled target d cfg pol xs m h v n k := by
  rw [Invocation.outcomes table,c.occurs,←c.workers.responses ok service free]
  simp only [c.stored]

theorem observe_all (service : Supplies c.graph c.workers.names d poll) (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
    (f : Output σ → β) :
    value ∈ rows.map (f ∘ Prod.snd) ↔ ∃ v n k, Occurs compiled target d cfg pol xs m h v n k ∧ f (v,n,k) = value := by
  rw [←List.map_map,List.mem_map]
  constructor
  · rintro ⟨⟨v,n,k⟩,mem,eq⟩
    exact ⟨v,n,k,(c.all_outputs ok free service table).mp mem,eq⟩
  · rintro ⟨v,n,k,seen,eq⟩
    exact ⟨_,(c.all_outputs ok free service table).mpr seen,eq⟩

end

omit fit in
theorem outputs (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows) :
    (v,n,k) ∈ rows.map Prod.snd ↔ Occurs compiled target d cfg pol xs m h v n k :=
  c.all_outputs ok (c.workers.permutable separated) service table

omit fit in
theorem observed (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
    (f : Output σ → β) :
    value ∈ rows.map (f ∘ Prod.snd) ↔ ∃ v n k, Occurs compiled target d cfg pol xs m h v n k ∧ f (v,n,k) = value :=
  c.observe_all ok (c.workers.permutable separated) service table f

theorem complete_iff : (Invocation.mk (src.map meaning) name poll pol xs m h).Complete ↔
    ∀ b, ∃ v n r k, Execution compiled target d cfg pol xs (m,b,h) (.returned v (n,r,k)) := by
  rw [Invocation.complete_iff]
  constructor
  · intro all b
    obtain ⟨r,⟨v,n,k⟩,run⟩ := all b
    refine ⟨v,n,r,k,?_⟩
    rw [Execution,c.at_root]
    exact ((c.workers.exact_iff ok service separated).mp ((c.stored _).mp run)).2
  · intro all b
    obtain ⟨v,n,r,k,run⟩ := all b
    rw [Execution,c.at_root] at run
    exact ⟨r,(v,n,k),(c.stored _).mpr ((c.workers.exact_iff ok service separated).mpr ⟨fit,run⟩)⟩

omit separated in
/-- Failure at every finite pair of exploration budgets
    yields one real execution with a supplier diagnostic or
    an infinite live path. Each such execution prevents any
    exhaustive table of completed responses. -/
theorem unfinished (layout : c.workers.Shareable xs poll) : ¬(Invocation.mk (src.map meaning) name poll pol xs m h).Complete ↔
    (∃ msg, Failing compiled target d cfg pol xs m h msg) ∨ Running compiled target d cfg pol xs m h := by
  rw [Invocation.complete_iff,←c.diverges ok fit layout service]
  simp only [←c.problems ok fit layout service,Diagnostics,Unbounded,c.origin,Except.ok.injEq,exists_eq_left']
  constructor
  · intro bad
    obtain ⟨b,no⟩ := Classical.not_forall.mp bad
    have empty : ¬Lexical.SmallStep.Converges (source (meaning c.front) pol (settled poll)) name xs (m,b,h) := by
      rintro ⟨v,⟨n,r,k⟩,run⟩
      exact no ⟨r,(v,n,k),_,rfl,run⟩
    by_cases err : ∃ msg, Diagnostic (meaning c.front) pol poll name xs (m,b,h) msg
    · obtain ⟨msg,e⟩ := err
      exact .inl ⟨msg,_,b,rfl,e⟩
    exact .inr ⟨_,b,rfl,(infinite_cases c.workers.toSequential ok fit service.words).mpr ⟨empty,err⟩⟩
  · rintro (⟨msg,_,b,rfl,err⟩|⟨_,b,rfl,inf⟩) done
    · obtain ⟨_,_,_,eq,run⟩ := done b
      cases Except.ok.inj eq
      exact alternative.mpr (.inr err.blocks) ⟨_,_,run⟩
    · obtain ⟨_,_,_,eq,run⟩ := done b
      cases Except.ok.inj eq
      exact inf.unfinished ⟨_,_,run⟩

omit separated in
theorem incomplete_iff (separated : c.workers.Coherent xs poll) : ¬(Invocation.mk (src.map meaning) name poll pol xs m h).Complete ↔
    (∃ msg, Failing compiled target d cfg pol xs m h msg) ∨ Running compiled target d cfg pol xs m h :=
  c.unfinished ok fit service (c.workers.shareable separated)

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
