-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Machine

namespace Vive.Core.Reference.OctetLifetime
open Scheduler (Activation Task)
open Interleaving
open Hosted (SameSlots)
open Counts
variable {p : Checked} {q : CheckedProc} {a : Activation} {site : Parallel.Site} {pc : Nat}
variable {live : List Nat} {s xs ys : Slots} {post : Slots → Prop}

theorem Body.launch (ok : Body p q) (known : Parallel.site q pc = .ok site) :
    arm p (table q) (active q pc) site.left ∧ arm p (table q) (active q pc) site.right ∧
    ∀ l r, active q (site.continuation l r) = active q pc := by
  have file := ok.route (ParallelReturn.site_calls q pc site known).2.1
  simp only [dispatch,show (table q).proc = q from rfl,known,Except.toOption,Option.any_some,worker,Bool.and_eq_true,decide_eq_true_eq] at file
  exact ⟨file.1.1,file.1.2,file.2⟩

theorem Same.chain (first : Same q live s xs) (second : Same q live xs ys) : Same q live s ys :=
  fun i held => (second i held).trans (first i held)

private theorem received {c : Parallel.Arm} (law : arm p (table q) live c) (found : Machine.findProc p c.name = .ok child)
    (post : SameSlots child (gather s c) xs) : Same q live s (restoreArgs (moveArgs s c.slots) c.slots xs) := by
  have prepared : prepareCall s c.slots [] = .ok (some (gather s c,[])) := prepare_empty s c.slots
  have same := receive (name := c.name) (ts := []) (ids := c.slots) (ws := []) (y := 0) (n := 0)
    (parents := []) (out := xs) law found prepared post
  simpa only [restoreParents,List.foldl_nil] using same

theorem joint (ll : arm p (table q) live site.left) (lr : arm p (table q) live site.right)
    (lf : Machine.findProc p site.left.name = .ok left) (rf : Machine.findProc p site.right.name = .ok right)
    (lp : SameSlots left (gather s site.left) xs) (rp : SameSlots right (gather s site.right) ys) :
    Same q live s (restoreArgs (restoreArgs (moveArgs s (site.left.slots ++ site.right.slots)) site.left.slots xs) site.right.slots ys) := by
  let middle := restoreArgs (moveArgs s site.left.slots) site.left.slots xs
  have same : gather middle site.right = gather s site.right := by
    unfold gather
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i member
    have kept := (ParallelReturn.sibling_captures site s xs ys).1 i member
    simp only [CallInventory.value_eq_join,middle,kept]
  rw [ParallelReturn.joined_slots]
  rw [←same] at rp
  exact (received ll lf lp).chain (received lr rf rp)

def joined (a : Activation) (site : Parallel.Site) (l r : Bool) (xs ys : Slots) : Machine.Frame :=
  ⟨a.frame.proc,site.continuation l r,restoreArgs (restoreArgs a.frame.slots site.left.slots xs) site.right.slots ys⟩

/-- Each worker accounts for its own leases. The parent retains its
    outstanding regions while their windows are in the children. -/
inductive Tree (p : Checked) : (Slots → Prop) → Task → Counts → Prop
  | active {a : Activation} (state : State p goal a.frame a.stack credits) : Tree p goal (.active a) credits
  | done {goal : Slots → Prop} (kept : goal slots) : Tree p goal (.returned (.returned ok slots) held banks) empty
  | fault : Tree p goal (.returned (.fault msg) held banks) credits
  | fork {v : Activation} {gate : Parallel.Site} (left : Tree p first lt l) (right : Tree p second rt r)
      (resume : ∀ a b xs ys, first xs → second ys → State p goal (joined v gate a b xs ys) v.stack parked) :
      Tree p goal (.joining v gate cut lt rt) (add l (add r parked))

theorem State.fork (h : State p post a.frame a.stack funds) (plan : Covers p)
    (gate : Parallel.site a.frame.proc a.frame.pc = .ok site)
    (left : Machine.findProc p site.left.name = .ok lp) (right : Machine.findProc p site.right.name = .ok rp) :
    Tree p post (.joining (suspend a site) site cut
      (.active {frame := Machine.frame lp (gather a.frame.slots site.left),held := lh,banks := lb})
      (.active {frame := Machine.frame rp (gather a.frame.slots site.right),held := rh,banks := rb})) funds := by
  let q := a.frame.proc
  let s := a.frame.slots
  have body := h.1.body
  obtain ⟨_,_,⟨_,ls⟩,⟨_,rs,_⟩⟩ := ParallelReturn.site_calls q _ site gate
  have lsize : (gather s site.left).size = lp.decl.args.length := by simp [gather,body.arity ls left]
  have rsize : (gather s site.right).size = rp.decl.args.length := by simp [gather,body.arity rs right]
  have l := State.start (plan.body (Hosted.found left)) lsize
  have r := State.start (plan.body (Hosted.found right)) rsize
  obtain ⟨first,second,exit⟩ := body.launch gate
  rw [show funds = add empty (add empty funds) by rw [empty_add,empty_add]]
  refine .fork (.active l) (.active r) ?_
  intro lt rt xs ys x y
  exact h.keep (by simp [suspend,restoreArgs_size,moveArgs_size]) (exit lt rt).symm (joint first second left right x y)

end Vive.Core.Reference.OctetLifetime
