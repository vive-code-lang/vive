-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Entering
import ViveProofs.Renderer.Groups.Leaving

/-! Transfer each published host output to its actual object in the
    caller. A by-value argument's formal must be an input, so the
    adapter keeps its cell even when the declaration retires its slot. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Reply)
open ScalarC.Hosted
open ScalarC.Workers (binding)
open Renderer.Groups (Stored actuals)
variable {registry : Catalog} {p : Checked} {texts : List String} {b : Bridge registry p texts}
variable {ds : Option (List String)} {n : Typing.Notes} {s : Slots} {store : Store} {i j : Nat}
variable {ps : Ports} {reply : Reply}

abbrev producedSlots (b : Bridge registry p texts) (s : Slots) (r : Reply) := produce b.profile (actuals s b.args) r
abbrev restored (b : Bridge registry p texts) (s : Slots) (r : Reply) := Groups.restored s b.args (producedSlots b s r)
abbrev patched (b : Bridge registry p texts) (store : Store) (r : Reply) := b.handler.updated (privateFrame b store) r
abbrev resumed (b : Bridge registry p texts) (store : Store) (r : Reply) := b.site.restore b.address store (patched b store r)

theorem promised {q : CheckedProc} (out : Outgoing (ports q.decl) ok slots cells) : Workers.SuppliedExit q ok slots := by
  intro i arg pos needed
  obtain ⟨_,_,ready⟩ := out _ _ (port_find pos)
  obtain ⟨word,_,held⟩ := ready (by simpa using needed)
  exact ⟨.word word,Option.join_eq_some.mp ((CallInventory.value_eq_join ..).symm.trans held)⟩

private theorem actual_cell (out : Outgoing ps reply.ok (produce ps s reply) cells) (mode : ps[i]? = some port) :
    ∃ old, cells i = some ⟨.u64,old,true⟩ ∧ ∀ v, (produce ps s reply)[i]? = some (some v) →
      ∃ n, old = some n ∧ CType.u64.Fits n ∧ Workers.Payload .u64 v n := by
  obtain ⟨old,cell,ready⟩ := out i port mode
  refine ⟨old,cell,?_⟩
  intro v at_
  have val : (produce ps s reply)[i]! = some v := by rw [CallInventory.value_eq_join,at_]; rfl
  have active : port.live reply.ok := by
    rw [produced_at mode] at val
    split at val
    · assumption
    · contradiction
  obtain ⟨k,rfl,stored⟩ := ready active
  cases Option.some.inj (val.symm.trans stored)
  exact ⟨k.toNat,rfl,word_range k,Workers.payload_word k⟩

private theorem at_parent (live : Stored b.caller store s) (pre : Before b n s) (path : Route b n i j) :
    resumed b store reply (b.address path.parent.place) = patched b store reply j := by
  unfold resumed Invocation.restore
  rw [path.reference]
  cases hp : path.child.pointer
  · have input := via_value path hp
    simp only [Bool.false_eq_true,↓reduceIte,patched,updates b.callee.shape path.mode]
    simp [Port.write,input,cell_eq live pre path]
  · rfl

private theorem separate (valid : b.Enter n) (away : i ∉ b.args) (var : binding b.caller.worker i = some v) :
    b.site.referent b.address (b.address v.place) = none := by
  refine Groups.no_reference ?_ away var
  intro j arg actual
  have bound := (List.getElem?_eq_some_iff.mp actual).1
  rw [valid.2.2.1] at bound
  obtain ⟨k,pos,⟨path⟩⟩ := routeAt valid bound
  cases Option.some.inj (path.actual.symm.trans actual)
  exact ⟨k,List.mem_of_getElem? pos,path.parent,path.src,rfl⟩

theorem preserved (valid : b.Enter n) (live : Stored b.caller store s) (pre : Before b n s)
    (out : Outgoing b.profile reply.ok (producedSlots b s reply) (patched b store reply)) :
    Stored b.caller (resumed b store reply) (restored b s reply) := by
  refine ⟨fun var => by simpa using live.bound var,?_⟩
  intro i v var
  by_cases arg : i ∈ b.args
  · obtain ⟨j,pos,rest⟩ := Groups.received (out := producedSlots b s reply) arg (live.bound var)
    obtain ⟨path⟩ := route valid pos
    cases Option.some.inj (var.symm.trans path.src)
    have inside := (List.getElem?_eq_some_iff.mp path.mode).1
    rw [rest (by simpa only [produce_size] using inside),path.ty,at_parent live pre path]
    exact actual_cell out path.mode
  · rw [Groups.outside arg]
    simpa [resumed,Invocation.restore,separate valid arg var] using live.object i _ var

theorem exit (valid : b.Valid ds n) (ok : Bool) : b.Exit n ok := by
  cases ok
  · exact valid.2.2.2.2.2
  · exact valid.2.2.2.2.1

theorem ready_after (valid : b.Valid ds n) (ready : Workers.Ready p root n b.caller.proc b.pc s)
    (site : b.caller.proc.code[b.pc]? = some b.instruction)
    (out : Outgoing b.profile reply.ok (producedSlots b s reply) cells) :
    Workers.Ready p root n b.caller.proc (b.edge reply.ok) (restored b s reply) := by
  have h := Groups.supplied_after (promised out) ready.supplied (exit valid reply.ok).2.2
  refine ⟨?_,h⟩
  cases reply.ok with
  | false =>
    cases valid.2.2.2.1 with
    | inl h => exact .next ready.reached site (.refusal h)
    | inr same =>
      change Typing.Reached p root n b.caller.proc b.no
      rw [←same]
      exact .next ready.reached site .success
  | true => exact .next ready.reached site .success

end ViveProofs.Renderer.Hosted
