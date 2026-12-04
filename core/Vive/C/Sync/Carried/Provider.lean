-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Storage

/-! Connect the method’s raw request and reply to the parsed synchronization provider. Each supplied scenario determines the provider action and the new handle table. The cell’s prelude and cleanup act only on the one specified backing pointer. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}

private theorem service (role : Role) : Lock.run header text h e (x.values.ask role) bytes =
    Lock.provider text h (role.request e.source x.handle x.values.full) := by
  cases role <;> first | rfl | (rename_i o; cases o <;> rfl)

private theorem answer_eq (role : Role) (b : Bool) :
    Lock.reply (role.answer x.handle x.values.full b) = some (x.values.raw role b).reply := by
  cases b <;> cases role <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem sends (lib : Shared.Checked text)
    (post_ : Shared.Transition h.shared (r.request e.source x.handle x.values.full) ⟨table,r.answer x.handle x.values.full b,events⟩) :
    Served header text e h (x.values.raw r b) {h with shared := table} bytes := by
  have valid := Shared.allowed_iff.mpr post_.ready
  refine ⟨[.shared (r.request e.source x.handle x.values.full) events],?_⟩
  change Lock.run header text h e (x.values.ask r) bytes = _
  rw [service]
  simp [Lock.provider,valid,post_.executes lib,answer_eq,guard]

def before (s : Scenario) (x : Input α) (h : Heap α) := match s.role with
  | .create | .call .unlock => stored h x
  | _ => h

private theorem same : (before s x h).shared = h.shared := by unfold before; split <;> rfl

def delivered (s : Scenario) (e : Choices) (x : Input α) (h : Heap α) (old : Buf) :=
  {before s x h with shared := s.table e.source h.shared x.handle x.values.full old}

variable (lib : Lock.Library header text) (ok : s.ready e x h old)
include lib ok

private theorem issue (active : s ≠ .noBuffer) : Served header text e (before s x h)
    (x.values.raw s.role s.decision.ok) (delivered s e x h old) bytes := by
  obtain ⟨es,got⟩ := Scenario.transition active ok.1 ok.2.1
  exact sends lib.shared (by rw [same]; exact got)

private theorem opening (active : s ≠ .noBuffer) (nz : 0 < bytes.toNat) :
    Chain bytes header text e h (x.values.opening s.role) (before s x h) := by
  have backing := ok.2.2
  cases s <;> first | contradiction | exact .nil | exact fresh lib nz backing |
    (obtain ⟨_,_,hit⟩ := backing; exact .next (wrote hit) .nil)

private theorem finishing (active : s ≠ .noBuffer) :
    Chain bytes header text e (delivered s e x h old) (x.values.suffix s.role s.decision.ok) (s.final_ e x h old) := by
  have backing := ok.2.2
  cases s <;> first | contradiction | exact .nil | try exact recover lib backing
  case locked => exact .next (took (h := delivered _ e x h old) backing.2) .nil
  case closed => exact dispose (h := delivered .closed e x h old) lib backing

theorem basic (nz : 0 < bytes.toNat) :
    Chain bytes header text e h (x.values.ops s.role s.decision 0) (s.final_ e x h old) := by
  by_cases mode : s = .noBuffer
  · subst s; exact .next (exhausted lib nz ok.2.2) .nil
  have not_ : s.decision ≠ .exhausted := by cases s <;> first | contradiction | simp [Scenario.decision]
  simp only [Values.ops,not_,↓reduceIte,List.replicate_zero,List.append_nil]
  exact (opening lib ok mode nz).append (.next (issue lib ok mode) (finishing lib ok mode))

end Vive.C.Sync.Carried
