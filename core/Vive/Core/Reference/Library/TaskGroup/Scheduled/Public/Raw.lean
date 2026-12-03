-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Selection

/-! Derive the raw worker replies from the same ABI and
    transport contracts used for the serial task group.
    A successful lock requires a resident, typed queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}
open Provider (Oracle)
open SharedCell (Binding Available full)
variable {x : Group.Input} {oracle_ : Oracle Store} {op : SharedCell.Operation} {id_ : UInt64}
  {before after : Store} {v : Value} {m : Memory} {out : Effect}

abbrev Sent (oracle_ : Oracle Store) (op : SharedCell.Operation) (id_ : UInt64) (v : Value) :=
  oracle_ (.external op.symbol) (op.raw id_ v false)

def Queues (f : Method p dst) (oracle_ : Oracle Store) :=
  ∀ {id_ m before out after}, Sent oracle_ take_ id_ (.word 0) m before out after → out.ok →
    ∀ ty desc, before.bank id_ = .ready ty desc → ∃ v, desc = full v ∧ Valid f v

structure Contract (l : Group.Linked source p q) (x : Group.Input) (oracle_ : Oracle Store) : Prop where
  supply : Group.Supply l x oracle_ id
  queues : Queues l.dispatch.lane.method oracle_

structure Receipt (op : SharedCell.Operation) (ty : Ty) (id_ : UInt64) (v : Value)
    (m : Memory) (before : Store) (out : Effect) (after : Store) : Prop where
  publication : op.responds id_ v out
  change : op.change ty id_ (op.receive v out) out.ok before.bank after.bank
  shares : after.shares = counted op id_ before.shares
  tokens : after.tokens = before.tokens
  memory : out.mem = m

variable (c : Contract l x oracle_)
include c

private theorem received (b : Binding p q' op) (kind : op.route b.element = op.route l.element)
    (available : out.ok → Available op before.bank id_) (sent : Sent oracle_ op id_ v m before out after) :
    Receipt op b.element id_ v m before out after := by
  have ports := c.supply.ports id_
  have law := ports.cell b kind v
  have send_ := b.transport (law.staged.send _ _ _ _ sent)
  have info : op.filled out ∧ op.change b.element id_ (op.receive v out) out.ok before.bank after.bank := by
    by_cases yes : out.ok
    · exact SharedCell.Operation.transported (available yes) send_
    · exact ⟨fun _ _ ok => (yes ok).elim,by simpa [SharedCell.Operation.transfers,SharedCell.Operation.change,yes] using send_⟩
  obtain ⟨n,t⟩ := ports.count op _ _ _ _ _ _ sent
  exact ⟨SharedCell.responds b.profile (law.staged.publish _ _ _ _ sent) info.1,info.2,n,t,law.memory op.unborrowed sent⟩

theorem Contract.acquire (sent : Sent oracle_ take_ id_ (.word 0) m before out after) :
    Receipt take_ l.dispatch.element id_ (.word 0) m before out after := by
  apply received c l.dispatch.lane.lock.binding (congrArg take_.route l.workerType) _ sent
  intro ok _ ty desc old
  obtain ⟨v,eq,_⟩ := c.queues sent ok ty desc old
  exact ⟨v,eq⟩

theorem Contract.loaded (sent : Sent oracle_ take_ id_ (.word 0) m before out after) (ok : out.ok) :
    Valid l.dispatch.lane.method (take_.receive (.word 0) out) := by
  have prior := (c.acquire sent).change
  simp only [SharedCell.Operation.change,ok,↓reduceIte] at prior
  obtain ⟨v,eq,valid⟩ := c.queues sent ok _ _ prior.1
  exact payload_eq eq ▸ valid

theorem Contract.unlock (sent : Sent oracle_ .unlock id_ v m before out after) :
    Receipt .unlock l.dispatch.lane.unlock.binding.element id_ v m before out after :=
  received c l.dispatch.lane.unlock.binding
    (congrArg SharedCell.Operation.unlock.route (l.dispatch.lane.same.trans l.workerType)) (fun _ h => by cases h) sent

theorem Contract.retain (sent : Sent oracle_ .retain id_ (.word 0) m before out after) :
    Receipt .retain l.dispatch.clone.binding.element id_ (.word 0) m before out after :=
  received c l.dispatch.clone.binding rfl (fun _ h => by cases h) sent

theorem Contract.release (sent : Sent oracle_ .release id_ (.word 0) m before out after) :
    Receipt .release l.dispatch.release.binding.element id_ (.word 0) m before out after :=
  received c l.dispatch.release.binding rfl (fun _ h => by cases h) sent

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
