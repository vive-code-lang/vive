-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Public
import Vive.C.Sync.Lock.Budgets

/-! For a legal retry path the emitted shared edit returns exactly when its physical interaction budget covers the whole path. Every completed worker or export invocation therefore has the same result, journal, restored tables and low-level effects, including at a caller-chosen budget. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (concrete Program)
open Native (published)
variable {p : Program} {cfg : Config} {n : UInt64} {x : Keys} {kind : PathKind} {h : Heap} {service : Service}

def PathKind.cost : PathKind → Nat
  | .exhausted => 1
  | .refused => 5
  | .worked locks second closes => (if second then 15 else 12) + locks + closes

theorem Values.length (v : Values W) (k : PathKind) : (v.events k).length = k.cost := by
  cases k
  · rfl
  · rfl
  · rename_i m b n
    cases b <;> simp [PathKind.cost,Values.events,Values.creation,Values.allocation,Values.edits,Values.update,
      Values.retirement,Values.try_,Values.release] <;> omega

variable (pl : Plan p sym cfg) (lib : Library header text) (free : Ready h x kind)
  (supply : offers h actor service 0 ((values cfg n x).events kind))

include pl lib free supply in
theorem Plan.fuel :
    let v := values cfg n x
    let xs := v.events kind
    ∃ es, Issued header text service 0 h xs h es ∧
      ∀ k, execute p sym header text modes (args n) service h k =
        if xs.length ≤ k then some ⟨returned n (v.answer kind),xs,h,es⟩ else none := by
  let v := values cfg n x
  let xs := v.events kind
  obtain ⟨es,issued,done_⟩ := pl.completes lib free supply (Nat.le_refl xs.length)
  let out : Outcome := ⟨returned n (v.answer kind),xs,h,es⟩
  have any : ∀ f, out.journal.length ≤ f → execute p sym header text modes (args n) service h f = some out :=
    fun _ le => Engine.more done_ le
  exact ⟨es,issued,fun k => Engine.exact_budget (out := out) (n := k) any⟩

variable (img : Image u pub sym cfg) {old : Option UInt64}
include img lib free supply

theorem Image.fuel :
    let v := values cfg n x
    let xs := v.events kind
    ∃ es, Issued header text service 0 h xs h es ∧
      ∀ k, invoke u pub header text n old service h k =
        if xs.length ≤ k then some ⟨published old (v.answer kind),xs,h,es⟩ else none := by
  obtain ⟨es,sent,ok⟩ := img.validated.fuel lib free supply
  refine ⟨es,sent,fun k => ?_⟩
  by_cases enough : ((values cfg n x).events kind).length ≤ k
  · simp only [invoke,img.wrapper,bind,Option.bind,ok,if_pos enough]
    cases (values cfg n x).answer kind <;> rfl
  · simp [invoke,img.wrapper,ok,enough]

theorem Image.budget : (invoke u pub header text n old service h k).isSome ↔ kind.cost ≤ k := by
  obtain ⟨_,_,eq⟩ := img.fuel (old := old) lib free supply
  rw [eq,Values.length]
  split <;> simp_all

theorem Image.observation (run_ : invoke u pub header text n old service h k = some out) :
    let v := values cfg n x
    let xs := v.events kind
    xs.length ≤ k ∧ Issued header text service 0 h xs h out.effects ∧
      out.value = published old (v.answer kind) ∧ out.journal = xs ∧ out.heap = h := by
  obtain ⟨es,sent,eq⟩ := img.fuel (old := old) lib free supply
  rw [eq] at run_
  split at run_
  · cases run_
    exact ⟨by assumption,sent,rfl,rfl,rfl⟩
  · contradiction

end Vive.C.Sync.Lock
