-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Step

/-! Realize a shared-cell scenario at the typed provider. Initial allocation uses the actual reservation policy. The prescribed raw operation changes the reference counts and ownership as in the physical method. Terminal recovery releases the corresponding source credit. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
variable {f : Ref p}
variable {s : Scenario} {j : Shared.External} {old : Value} {mem : Memory}

theorem Stream.append (a : Stream lib e x first xs mid) (b : Stream lib e x mid ys last) :
    Stream lib e x first (xs++ys) last := by
  induction a with | nil => exact b | cons one _ ih => exact .cons one (ih b)

def Funded (r : Role) (d : Decision) (policy : Core.RunPolicy) (mem : Memory) :=
  r = .create → (Core.Reference.request policy mem 1).1 = decide (d ≠ .exhausted)

def first (policy : Core.RunPolicy) (mem : Memory) (r : Role) :=
  if r = .create then (Core.Reference.request policy mem 1).2 else mem

def finalMem (policy : Core.RunPolicy) (mem : Memory) (r : Role) (d : Decision) :=
  let after_ := first policy mem r
  match r,d with
  | .create,.denied | .call .close,.accepted => SharedCell.dispose after_
  | _,_ => after_

def expected (s : Scenario) (j : Shared.External) (x : Sample) (h : Host) (old : Value) :=
  s.table j h.heap x.key (SharedCell.full x.item) old

private theorem stepLocal (good : Local.permitted x.policy mem a)
    (more : Stream lib e x ⟨Local.after_ x.policy mem a,h⟩ xs last) :
    Stream lib e x ⟨mem,h⟩ (.local_ a :: xs) last :=
  .cons (show Serves lib e x ⟨mem,h⟩ (.local_ a) ⟨_,h⟩ from ⟨good,rfl⟩) more

private theorem opening (fund : r = .create → (Core.Reference.request x.policy mem 1).1 = true) :
    Stream lib e x ⟨mem,h⟩ r.before ⟨first x.policy mem r,h⟩ := by
  cases r with
  | create => exact stepLocal (a := .init true) (fund rfl) (stepLocal (a := .put) trivial .nil)
  | call op => cases op <;> first | exact .nil | exact stepLocal (a := .put) trivial .nil

private theorem ending (valid : d ≠ .exhausted) :
    Stream lib e x ⟨first x.policy mem r,h⟩ (r.after_ d.ok) ⟨finalMem x.policy mem r d,h⟩ := by
  cases d <;> try contradiction
  all_goals cases r
  all_goals try (rename_i o; cases o)
  all_goals first | exact .nil | exact stepLocal (a := .take) trivial .nil |
    exact stepLocal (a := .take) trivial (stepLocal (a := .free) trivial .nil)

def Ready (s : Scenario) (e : Shared.External) (x : Sample) (h : Host) (old : Value) :=
  s.valid e x.key ∧ s.has e h.heap x.key (SharedCell.full x.item) old

theorem served (conf : options x s.role e h = j) (ok : Ready s j x h old) (run : s ≠ .noBuffer) :
    ∃ k, Received x s.role s.decision.ok lib e h k ∧ k.heap = expected s j x h old := by
  obtain ⟨es,tr⟩ := Scenario.transition run ok.1 ok.2
  exact send lib (events := es) (by unfold call; rw [conf]; exact tr)

def Supplies (s : Scenario) (lib : Installed text) (e : Services) (j : Shared.External) (x : Sample)
    (h : Host) (old : Value) (count : Nat) :=
  ∃ k, Stream lib e x ⟨x.mem,h⟩ (s.role.calls s.decision count) ⟨finalMem x.policy x.mem s.role s.decision,k⟩ ∧
    k.heap = expected s j x h old

theorem supplies (fund : Funded s.role s.decision x.policy x.mem) (conf : options x s.role e h = j) (ok : Ready s j x h old) :
    Supplies s lib e j x h old 0 := by
  by_cases off : s = .noBuffer
  · subst s
    exact ⟨h,stepLocal (a := .init false) (fund rfl) .nil,rfl⟩
  have good : s.decision ≠ .exhausted := by cases s <;> first | contradiction | simp [Scenario.decision]
  have allowed : s.role = .create → (Core.Reference.request x.policy x.mem 1).1 = true :=
    fun ea => (fund ea).trans (decide_eq_true good)
  obtain ⟨k,raw_,post_⟩ := served (lib := lib) conf ok off
  refine ⟨k,?_,post_⟩
  simp only [Role.calls,good,↓reduceIte,List.replicate_zero,List.append_nil]
  have one : Serves lib e x ⟨first x.policy x.mem s.role,h⟩ (.raw s.role s.decision.ok) ⟨first x.policy x.mem s.role,k⟩ := ⟨rfl,raw_⟩
  exact (opening allowed).append (.cons one (ending good))

end Vive.C.Sync.Carried.Typed
