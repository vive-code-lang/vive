-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Shares
import Vive.Core.Reference.Library.Dialogue.Completion
import Vive.Core.Reference.Library.SharedCell

/-! The supplied implementation realizes the actual shared-cell wrappers. Every finite method return corresponds to a finite sequence of raw attempts. The result receives or sends the resident payload according to the selected role. A checked edit returns the same context, replacement payload, status and memory as its isolated editor. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Memory Effect Value)
open Core.Reference.Library
open SharedCell (Operation Binding Resident Available)
variable (s : Installed text)

def table (ty : Core.Ty) (s : State) := (load ty s).bank

theorem Installed.method {op : Operation} (c : Binding p q op) (available : Available op (table c.element h) key) :
    SharedCell.Returned p q op (serial s e).oracle policy key item m h stop mem k ↔
      ∃ n out, op.attempt (serial s e).oracle key item m h n out k ∧
        op.change c.element key (op.receive item out) out.ok (table c.element h) (table c.element k) ∧
        stop = op.outcome key (op.receive item out) out.ok ∧ mem = op.memory out :=
  c.returns (serial_implements.cell c rfl).staged available

theorem Installed.creation (c : SharedCell.Creation.Certificate p q) :
    SharedCell.Creation.Returned p q (serial s e).oracle policy item m h stop mem k ↔
      ∃ events, SharedCell.Creation.Journal (serial s e).oracle (table c.element) c.element policy m item h stop mem k events :=
  c.returns (serial_implements.create c rfl).staged

theorem Installed.edit {l : SharedCell.Edit.Linked p q} (checked : SharedCell.Edit.Verified src l)
    (resident : Resident (table l.lock.binding.element h) key) (typed : SharedCell.Edit.Input l (table l.lock.binding.element h) key ctx)
    (ran : SharedCell.Edit.Returned p q (serial s e).oracle policy key ctx m h stop mem k) :
    ∃ before after_ updated ok slots fuel, table l.lock.binding.element h key = .ready l.lock.binding.element (SharedCell.full before) ∧
      Core.Reference.Machine.exec p policy fuel (Core.Reference.Machine.frame l.editor.proc #[some ctx,some before]) [] m =
        .ok (.returned ok slots,mem) ∧
      slots[0]! = some updated ∧ slots[1]! = some after_ ∧ stop = .returned ok #[some (SharedCell.handle key),some updated] ∧
      table l.lock.binding.element k = Core.Reference.Provider.Shared.install (table l.lock.binding.element h) key
        (.ready l.lock.binding.element (SharedCell.full after_)) :=
  checked.update (serial_implements.cell l.lock.binding rfl)
    (fun _ => serial_implements.cell l.unlock.binding (congrArg Operation.unlock.route l.same)) resident typed ran

def primitive (op : Operation) (key : UInt64) (v : Value) (choose : Choices) (h : State) :=
  Shared.request op (choose op.symbol (op.raw key v false) h) key v

private theorem delivers {h : State} (ok : Shared.Ready h.heap call) (given : Shared.run text h.heap call = some out) :
    ∃ valid, shared s.shared h call m = .ok (call.effect m out.reply,h.update call out valid) := by
  unfold shared
  rw [dif_pos ok]
  split <;> rename_i eq
  · have := given.symm.trans ((s.shared.run _ _).trans eq)
    cases this
  · cases Option.some.inj (given.symm.trans ((s.shared.run _ _).trans eq))
    exact ⟨(s.shared.step h.valid ok given).live h.valid,rfl⟩

theorem Installed.direct {op : Operation} (c : Binding p q op) (available : Available op (table c.element h) key)
    (ok : Shared.Ready h.heap (primitive op key v e h)) (given : Shared.run text h.heap (primitive op key v e h) = some r)
    (reply : (primitive op key v e h).effect m r.reply = some out) (terminal : op.retry → out.ok) :
    ∃ valid, Dialogue.Replays (serial s e) p policy q (op.args key v) m h
      (op.outcome key (op.receive v out) out.ok) (op.memory out) (h.update (primitive op key v e h) r valid) := by
  obtain ⟨valid,exec⟩ := delivers (m := m) s ok given
  let k := h.update (primitive op key v e h) r valid
  have supplies_ : (serial s e).oracle (.external op.symbol) (op.raw key v false) m h out k := by
    refine ⟨c.body.callee.decl,c.body.external_,?_⟩
    have ext : c.body.callee.decl.nativeLeaf = some (.external op.symbol) := c.body.external_
    have sent : perform s (e op.symbol (op.raw key v false) h) op.symbol (op.raw key v false) m h = .ok (some out,k) := by
      have eq := shared_eq (s := s) (op := Shared.fromPublic op) (xs := op.raw key v false)
        (e := e op.symbol (op.raw key v false) h) (m := m) (h := h)
      rw [Shared.name,Shared.publicDecode] at eq
      rw [reply] at exec
      exact eq.trans exec
    simp [serial,driver,ext,sent,pure,Except.pure,bind,Except.bind]
  have calls : op.attempt (serial s e).oracle key v m h 0 out k := .stop supplies_ terminal
  have port : SharedCell.Transport c (serial s e).oracle (table c.element) key v := serial_implements.cell c rfl
  have state := SharedCell.Supply.transition (c := c) port.staged available calls
  obtain ⟨raw,ran,see⟩ := (s.method (policy := policy) c available).mpr ⟨0,out,calls,state.2,rfl,rfl⟩
  obtain ⟨n,enough⟩ := ran.replay coherent
  refine ⟨valid,n,fun fuel fit => ?_⟩
  rw [enough fuel fit]
  change Except.ok (Dialogue.visible _ _,_,_) = _
  rw [see]

end Vive.C.Sync.Runtime
