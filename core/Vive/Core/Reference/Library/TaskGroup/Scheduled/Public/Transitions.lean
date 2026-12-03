-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Raw

/-! The recognized request determines the worker journal
    transition from the provider's raw transport. Failed
    retries produce a silent, state-preserving transition. -/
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

open Dialogue (Exchange Reported)
open Cancellation (Emitted)
open Provider.Shared (install)
variable (c : Contract l x oracle_)
include c

private theorem take (sent : Sent oracle_ take_ id_ (.word 0) m before ⟨ok,slots,n⟩ after) :
    Effects m before (Notice.acquire id_ ok slots).marks n after := by
  let b := l.dispatch.lane.lock.binding
  let ports := c.ports id_
  have law := ports.cell b (congrArg take_.route l.workerType) (.word 0)
  have move := b.transport (law.staged.send _ _ _ _ sent)
  obtain ⟨shares,tokens⟩ := ports.count take_ _ _ _ _ _ _ sent
  have mem : n = m := law.memory take_.unborrowed sent
  subst n
  cases ok
  · rw [Store.ext (x := after) (y := before) move shares tokens]
    exact .nil
  · obtain ⟨desc,has,gave,seen⟩ := SharedCell.descriptor false (got := slots[2]!) move
    let final_ := {before with bank := install before.bank id_ (.held l.dispatch.element)}
    have done_ : after = final_ := Store.ext gave shares tokens
    rw [done_]
    change Effects _ _ [takeMark _ slots[2]!] _ _
    rw [seen,takeMark]
    cases h : readFull (some desc)
    · exact .step (.malformed has h) .nil
    · have contents := Option.some.inj (readFull_sound h)
      rw [contents] at has
      exact .step (.acquire has) .nil

private theorem give (sent : Sent oracle_ .unlock id_ v m before ⟨ok,slots,n⟩ after) :
    Effects m before (Notice.unlock id_ v ok slots).marks n after := by
  obtain ⟨_,move,shares,tokens,mem⟩ := c.unlock sent
  change n = m at mem; subst n
  cases ok
  · rw [Store.ext (x := after) (y := before) move shares tokens]
    exact .nil
  · obtain ⟨has,gave⟩ := move
    let final_ := {before with bank := install before.bank id_ (.ready l.dispatch.lane.unlock.binding.element (full v))}
    have done_ : after = final_ := Store.ext gave shares tokens
    rw [done_]
    exact .step (.unlock has) .nil

private theorem copy (sent : Sent oracle_ .retain id_ (.word 0) m before ⟨ok,slots,n⟩ after) :
    Effects m before (Notice.retain id_ ok slots).marks n after := by
  obtain ⟨_,move,shares,tokens,mem⟩ := c.retain sent
  change n = m at mem; subst n
  have same : after.bank = before.bank := by simpa [SharedCell.Operation.change] using move
  have done_ : after = {before with shares := counted .retain id_ before.shares} := Store.ext same shares tokens
  rw [done_]; exact .step .retain .nil

private theorem release (sent : Sent oracle_ .release id_ (.word 0) m before ⟨ok,slots,n⟩ after) :
    Effects m before (Notice.release id_ ok slots).marks n after := by
  obtain ⟨_,move,shares,tokens,mem⟩ := c.release sent
  change n = m at mem; subst n
  have same : after.bank = before.bank := by simpa [SharedCell.Operation.change] using move
  have done_ : after = {before with shares := counted .release id_ before.shares} := Store.ext same shares tokens
  rw [done_]; exact .step .release .nil

private theorem borrow (sent : Reported oracle_ m before req n after) (eq : Emitted req e) :
    Effects m before [.atomic e] n after := by
  let raw := c.ports 0
  have changed := raw.atomic _ _ _ _ _ _ sent eq
  obtain ⟨same,counts,rfl⟩ := raw.separate _ _ _ _ _ _ sent eq
  have done_ : after = {before with tokens := after.tokens} := Store.ext same counts rfl
  rw [done_]; exact .step (.atomic changed) .nil

private theorem recognized (kind : Notice req) (sent : Reported oracle_ m before req n after) :
    Effects m before kind.marks n after := by
  cases kind with
  | acquire => exact take c sent
  | unlock => exact give c sent
  | retain => exact copy c sent
  | release => exact release c sent
  | atomic _ eq => exact borrow c sent eq
  | read key ok slots =>
    change Effects m before (match slots[1]! with | some (.word w) => [.atomic (.load key w)] | _ => [.other]) n after
    split
    · rename_i found; exact borrow c sent (.load found)
    · exact .step .other .nil

theorem Contract.effects (sent : Reported oracle_ m before req n after) :
    Effects m before (reported req) n after := by
  unfold reported
  cases notice? req with
  | none => exact .step .other .nil
  | some x => exact recognized c x sent

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
