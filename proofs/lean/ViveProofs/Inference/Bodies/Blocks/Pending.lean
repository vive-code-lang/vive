-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Condition
import ViveProofs.Scheduling.Scope.Pending

/-! A branch starts each arm with the entering task obligations.
    In ordinary bodies that set is empty. The join therefore
    retains exactly the incoming observation state. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Arms

abbrev Set := Std.HashSet String
def Empty (s : Option Set) := ∀ x, s = some x → x.isEmpty = true

theorem empty_none : Empty none := by simp [Empty]
theorem empty_some {x : Set} (h : x.isEmpty = true) : Empty (some x) := by simp [Empty,h]

def reset (old : Set) (q : Problem) := {q with pending := old}

theorem restore {v : Set} (ctx : Entry allowed q) (blank : v.isEmpty = true) : Delta q (reset v q) [] := by
  have eq : Same q (reset v q) .block := by
    have same : obligations .block v = obligations .block q.pending := by simp [obligations,blank,ctx.settled]
    unfold Same background reset
    simp only [same]
  exact quiet ⟨ctx.context.ready.valid,ctx.context.ready.boolean,ctx.context.ready.anchors,ctx.context.ready.bindings⟩ eq rfl rfl

theorem same (a : Set) (q : Problem) (site : Site) (x : a.isEmpty) (y : q.pending.isEmpty) :
    samePending site a q = .ok () q := by
  apply Scheduling.Scope.samePending_iff.mpr
  exact ⟨fun k => iff_of_false (Std.HashSet.not_mem_of_isEmpty x) (Std.HashSet.not_mem_of_isEmpty y),rfl⟩

def next (site : Site) (prior : Option Set) (stop : Bool) : Solve (Option Set) := do
  if stop then return prior
  if let some s := prior then samePending site s
  return some (←get).pending

theorem next_spec (q : Problem) (h : q.pending.isEmpty) (prior : Option Set) (ok : Empty prior) (stop : Bool) :
    ∃ val, next site prior stop q = .ok val q ∧ Empty val ∧ val.isNone = (prior.isNone && stop) := by
  cases stop with
  | true => exact ⟨prior,rfl,ok,by simp⟩
  | false =>
    refine ⟨some q.pending,?_,empty_some h,by simp⟩
    cases prior with
    | none => rfl
    | some s =>
      have eq := same s q site (ok s rfl) h
      simp [next,Bind.bind,EStateM.bind,pure,EStateM.pure,eq]
      rfl

def close (prior : Option Set) : Solve Bool := do
  modify (reset (prior.getD {}))
  return prior.isNone

theorem close_spec (ctx : Entry allowed q) (ok : Empty prior) :
    Tracks q (world q) (fixed (Rule.value (fun _ => prior.isNone))) (close prior) := by
  let final := prior.getD {}
  have blank : final.isEmpty := by
    cases prior with
    | none => simp [final]
    | some p => exact ok p rfl
  have run : close prior q = .ok prior.isNone (reset final q) := rfl
  have d := restore ctx blank
  have res := Tracks.value (before := world q) (value := fun w => (prior.isNone,w))
    ctx.context run d (fun _ h => h) (fun _ => rfl)
  exact res.congr (by
    intro σ ⟨a,w⟩ ds
    simp [Rule.value,fixed,and_assoc,and_comm,and_left_comm])

theorem reset_spec {act : Solve α} (ctx : Entry allowed q) (before : Set) (e : before.isEmpty)
    (h : Tracks (reset before q) (world (reset before q)) spec act) :
    Tracks q (world q) spec (modify (reset before) >>= fun _ => act) :=
  h.enter (restore ctx e) (fun _ h => h)

end Arms

end ViveProofs.Inference.Bodies.Blocks
