-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Oracle
import Vive.Core.Reference.Library.TaskGroup.Group.Provider

/-! The parsed provider discharges the declared shared-cell contract. Primitive postings implement the shared bank’s four transfers, each retain or release changes the natural share count, and creation assigns exactly one share to a fresh cell. The cancellation registry stays disjoint. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Slots Memory Effect Value)
open Core.Reference.Provider (Oracle)
open Core.Reference.Library
open SharedCell (Binding Operation)
open SharedCell.Creation (accept reject sent symbol)
open TaskGroup (Store counted writeCount)
variable {s : Installed text} {oracle : Oracle σ} {map : σ → Store} (impl : Implements s ty oracle map)

include impl in
theorem Implements.honored {op : Shared.Op} (profile : Dialogue.abi d = op.profile)
    (port : (Core.Reference.Provider.Shared.port? d).map SharedCell.Route.ofPort = op.route ty) :
    SharedCell.Honored d op.symbol args oracle (fun h => (map h).bank) := by
  intro m h out k posted
  obtain ⟨_,a,q,t,decode,pre,post,step,reply⟩ := impl.shared posted
  obtain ⟨rfl,rfl⟩ := Shared.decoded decode
  simp only [pre,post]
  exact step.honored reply profile port

include impl in
theorem Implements.cell {op : Operation} (c : Binding p q op) (same : op.route c.element = op.route ty) :
    SharedCell.Transport c oracle (fun h => (map h).bank) key item := by
  have profile := c.profile.trans (Shared.profile op).symm
  have port := c.port.trans (same.trans (Shared.route op).symm)
  unfold SharedCell.Transport
  rw [← Shared.name op]
  exact impl.honored profile port

include impl in
theorem Implements.create (c : SharedCell.Creation.Certificate p q) (type_ : c.element = ty) :
    SharedCell.Creation.Contract c oracle (fun h => (map h).bank) item := by
  subst ty
  exact impl.honored (op := .create) c.profile c.posted

private theorem counted_eq (c : TaskGroup.Counts) (op : Operation) : Shared.delta c (Shared.request op e key v) r = counted op key c := by
  cases op <;> rfl

include impl in
theorem Implements.count {op : Operation} (call_ : oracle (.external op.symbol) (op.raw key item false) m h out k) :
    (map k).shares = counted op key (map h).shares ∧ (map k).tokens = (map h).tokens := by
  rw [←Shared.name op] at call_
  obtain ⟨e,a,q,t,d,pre,post,step,_⟩ := impl.shared call_
  rw [Shared.publicDecode] at d
  cases Option.some.inj d
  rw [pre,post]
  exact ⟨step.counted.trans (counted_eq _ _),rfl⟩

include impl in
theorem Implements.accepted (call_ : oracle (.external symbol) (sent value) m h (accept key mem) k) :
    (map h).shares key = 0 ∧ (map k).shares = writeCount (map h).shares key 1 ∧ (map k).tokens = (map h).tokens := by
  obtain ⟨e,a,q,t,d,pre,post,step,reply⟩ := impl.shared (op := .create) call_
  change some (Shared.Request.create (SharedCell.full value) e.key e.initialized) = some q at d
  cases d
  generalize e.key = fresh, e.initialized = valid at step reply
  rw [pre,post]
  cases step <;> cases reply
  rename_i hit _
  exact ⟨by simp [load,Shared.shares,hit,Shared.counted],by simp [load,Shared.counted],rfl⟩

include impl in
theorem Implements.refused (call_ : oracle (.external symbol) (sent value) m h (reject value mem) k) :
    (map k).shares = (map h).shares ∧ (map k).tokens = (map h).tokens := by
  obtain ⟨e,a,q,t,d,pre,post,step,reply⟩ := impl.shared (op := .create) call_
  change some (Shared.Request.create (SharedCell.full value) e.key e.initialized) = some q at d
  cases d
  generalize e.key = fresh, e.initialized = valid at step reply
  rw [pre,post]
  cases step <;> cases reply <;> exact ⟨rfl,rfl⟩

end Vive.C.Sync.Runtime
