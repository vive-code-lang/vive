-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Exhaustive
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Balance

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker)
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Enumeration (Rows)
variable {β : Type} {src : Result β} {meaning : β → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (valid_ : Valid F c.graph c.workers.names) (plan : c.workers.Protected xs)
  {batch : Cases α} {letters : List α} (all : ∀ a : α, a ∈ letters)
  (run : explore F (src.map meaning) name pol xs m letters depth tries fuel = some batch)

open History (pack)
open ViveProofs.Concurrency
variable {r : Interference.Source}

abbrev Candidate (α : Type) := List α × List Bool

def scenarios (batch : Cases α) : List (Candidate α) :=
  batch.flatMap fun (labels,rows) => (rows.map Prod.fst).map fun bs => (labels,bs)

omit [Inhabited α] in
theorem scenario : (labels,bs) ∈ scenarios (α := α) batch ↔ ∃ rows, (labels,rows) ∈ batch ∧ bs ∈ rows.map Prod.fst := by
  constructor
  · intro h
    obtain ⟨⟨_,rows⟩,loc,val⟩ := List.mem_flatMap.mp h
    obtain ⟨_,mem,eq⟩ := List.mem_map.mp val
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rows,loc,mem⟩
  · rintro ⟨rows,loc,val⟩
    exact List.mem_flatMap.mpr ⟨(labels,rows),loc,List.mem_map.mpr ⟨bs,val,rfl⟩⟩

def Time (r : Interference.Source) (F : Family α) (x : Candidate α) (n : Nat) :=
  Deadline.Serial (system r (strict F) x.1) x.2 n

def Maximum (r : Interference.Source) (F : Family α) (batch : Cases α) (n : Nat) :=
  (∃ x ∈ scenarios batch, Time r F x n) ∧ ∀ x ∈ scenarios batch, ∃ k ≤ n, Time r F x k

structure Complete (r : Interference.Source) (F : Family α) (batch : Cases α) : Prop where
  reads : ∀ x ∈ scenarios batch, ∃ k, Time r F x k
  covers : ∀ labels b, ∃ x ∈ scenarios batch, Agrees x.1 labels ∧ ∃ tail, b = pack x.2 tail

theorem Complete.maximum (ok : Complete r F batch) : ∃ n, Maximum r F batch n := by
  obtain ⟨_,loc,_⟩ := ok.covers [] marker
  exact Admission.maximum _ (List.ne_nil_of_mem loc) ok.reads

variable (cfg : RunOptions)
include c ok valid_ all run cfg

theorem complete : Complete (origin c.workers cfg pol xs m) F batch where
  reads := by
    rintro ⟨pre,bs⟩ member
    obtain ⟨rows,loc,mem⟩ := scenario.mp member
    have table := listed run loc
    exact (c.timings (cfg := cfg) ok valid_.strict_service table).all bs mem
  covers := by
    intro labels b
    obtain ⟨pre,mem,agrees⟩ := covered all labels depth
    obtain ⟨rows,loc⟩ := contains run mem
    have table := listed run loc
    obtain ⟨bs,hit,suffix⟩ := (c.timings (cfg := cfg) ok valid_.strict_service table).covers b
    exact ⟨(pre,bs),scenario.mpr ⟨rows,loc,hit⟩,agrees,suffix⟩

omit ok cfg valid_ in
theorem fits : aligned c.workers.proc xs := by
  obtain ⟨pre,mem,_⟩ := covered all [] depth
  obtain ⟨rows,loc⟩ := contains run mem
  have table := listed run loc
  exact c.fitted table

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
