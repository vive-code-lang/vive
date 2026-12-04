-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Translation
import ViveProofs.Scheduling.Admission.Dynamic.External.Service
import ViveProofs.Scheduling.Admission.Dynamic.External.Evaluation

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Runtime.Service (RunOptions)
open Lexical (Packet)
open Lexical.Borrowed (Actuals aligned)
open Interleaving

def AtRoot (compiled : Result Checked) (target : String) (f : Checked → CheckedProc → Prop) :=
  ∃ graph names q, (compiled >>= fun input => input.prepareRoots target) = .ok (graph,names) ∧
    graph.findProc? target = some q ∧ f graph q

/-- A public scheduling observation from the selected graph of
    an actual compiler result, including the final host state. -/
def Occurs (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (start_ : σ) (v : Option Packet) (n : Memory) (last : σ) :=
  AtRoot compiled target fun graph q => ∃ ticks vote, ResultAt graph q d cfg pol xs m start_ v n last ticks vote

def interpret (src : Result Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ)
    (fuel tries : Nat) (name : String) (xs : Actuals) (x : Store σ) :=
  src.toOption.bind fun p => evaluate p pol poll fuel tries name xs x

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}

theorem at_root : AtRoot compiled target f ↔ f c.graph c.workers.proc := by
  simp only [AtRoot,c.built,bind,Except.bind,c.selected,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨rfl,rfl⟩,sel,run⟩
    cases Option.some.inj (sel.symm.trans c.workers.selected)
    exact run
  · exact fun h => ⟨_,_,_,⟨rfl,rfl⟩,c.workers.selected,h⟩

theorem occurs : Occurs compiled target d cfg pol xs m h v n k ↔ ∃ ticks vote, c.workers.ResultAt d cfg pol xs m h v n k ticks vote := c.at_root

theorem reads {x z : Store σ} :
    (∃ fuel tries log, interpret (src.map meaning) pol poll fuel tries name xs x = some (log,v,z)) ↔
      (source (meaning c.front) pol (settled poll)).produces name xs x v z := by
  rw [c.origin]
  exact evaluate_iff

variable (ok : c.workers.valid xs) (provided : Supplies c.graph c.workers.names d poll)
  (ready : Runnable.Accepts c.graph c.workers.names d)
include c ok provided ready

theorem left_iff {x z : Store σ} :
    (∃ fuel tries log, interpret (src.map meaning) pol poll fuel tries name xs x = some (log,v,z)) ↔
      aligned c.workers.proc xs ∧ ∃ n, c.workers.Done d cfg pol xs x v z (List.replicate n 0) :=
  c.reads.trans (c.workers.left_iff ok provided ready)

theorem realized {x z : Store σ} (r : interpret (src.map meaning) pol poll fuel tries name xs x = some (log,v,z)) :
    Occurs compiled target d cfg pol xs x.1 x.2.2 v z.1 z.2.2 :=
  c.occurs.mpr (c.workers.realized ok provided ready (c.reads.mp ⟨_,_,_,r⟩))

omit provided ready in
/-- The staged word ABI automatically meets both supplier laws.
    Each initialized value is published only on its declared exit. -/
theorem word_run (cover : WordService.covers layouts c.graph) {gen : WordService.Generator σ} {x z : Store σ}
    (r : interpret (src.map meaning) pol (WordService.build layouts gen) fuel tries name xs x = some (log,v,z)) :
    Occurs compiled target (driver (WordService.build layouts gen)) cfg pol xs x.1 x.2.2 v z.1 z.2.2 :=
  c.realized ok (WordService.realizes cover gen) (WordService.accepts _ _) r

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
