-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Machine

namespace Vive.Core.Reference.ByteOrigin
open Scheduler (Activation Task)
open Interleaving
open OctetLifetime (Counts joined)
open OctetLifetime.Counts (add empty)
variable [Measure] {p : Checked} {a : Activation} {site : Parallel.Site} {s params xs ys : Slots} {r : Row}
variable {v : ByteView} {i j : Nat} {outside : Counts} {post : Slots → Prop}

private theorem republished (old : Every p caller (scope p caller params live s) (roots r) s) {arm : Parallel.Arm}
    (found : Machine.findProc p arm.name = .ok child) (width : arm.slots.length = child.decl.args.length)
    (agree : aligned p caller child arm.slots) (received : Returned p child (gather s arm) xs) (which : arm.slots[j]? = some i) (read : Present xs[j]! v) :
    Permitted (scope p caller params live s) (call p r arm.name arm.slots i) (span p caller i v) := by
  have entered : prepareCall s arm.slots [] = .ok (some (gather s arm,[])) := prepare_empty s arm.slots
  have variant := width ▸ (List.getElem?_eq_some_iff.mp which).1
  have source := (received.installed (old.prepare agree entered) variant _ read).move (call_output found which)
  simpa only [span, aligned_slot agree which] using source

theorem joint (old : Every p caller (scope p caller params live s) (roots r) s)
    (lf : Machine.findProc p site.left.name = .ok lp) (l : site.left.slots.length = lp.decl.args.length)
    (rf : Machine.findProc p site.right.name = .ok rp) (rsize : site.right.slots.length = rp.decl.args.length)
    (la : aligned p caller lp site.left.slots) (ra : aligned p caller rp site.right.slots)
    (left : Returned p lp (gather s site.left) xs) (right : Returned p rp (gather s site.right) ys) :
    Every p caller (scope p caller params live s) (both p r site)
      (restoreArgs (restoreArgs (moveArgs s (site.left.slots ++ site.right.slots)) site.left.slots xs) site.right.slots ys) := by
  intro i v member
  rcases reinstalls member with first | ⟨j,actual,source⟩
  · have parent : Permitted (scope p caller params live s) (call p r site.left.name site.left.slots i) (span p caller i v) := by
      rcases reinstalls first with prior | ⟨j,actual,source⟩
      · exact (old i v prior.moved.2).move (call_arg lf)
      · exact republished old lf l la left actual source
    exact parent.move (fun _ => List.mem_append_left _)
  · exact (republished old rf rsize ra right actual source).move (fun _ => List.mem_append_right _)

/-- Both workers inherit the parent's backing grants. Their own local
    claims are accounted for independently during an interleaving. -/
inductive Tree (p : Checked) : Counts → (Slots → Prop) → Task → Counts → Prop
  | active {a : Activation} {pool : Counts} (state : State p pool goal a.frame a.stack held) : Tree p pool goal (.active a) held
  | done {goal : Slots → Prop} (kept : goal slots) : Tree p pool goal (.returned (.returned ok slots) held banks) empty
  | fault : Tree p pool goal (.returned (.fault msg) held banks) credits
  | fork {a : Activation} {gate : Parallel.Site} {l r : Counts}
      (left : Tree p (add parent pool) first lt l) (right : Tree p (add parent pool) second rt r)
      (resume : ∀ b c xs ys, first xs → second ys → State p pool goal (OctetLifetime.joined a gate b c xs ys) a.stack parent) :
      Tree p pool goal (.joining a gate cut lt rt) (add l (add r parent))

theorem State.fork (h : State p outside post a.frame a.stack funds) (plan : Plan p) (typed : Typed p a.frame)
    (gate : Parallel.site a.frame.proc a.frame.pc = .ok site)
    (left : Machine.findProc p site.left.name = .ok lp) (right : Machine.findProc p site.right.name = .ok rp) :
    Tree p outside post (.joining (suspend a site) site cut
      (.active {frame := Machine.frame lp (gather a.frame.slots site.left),held := lh,banks := lb})
      (.active {frame := Machine.frame rp (gather a.frame.slots site.right),held := rh,banks := rb})) funds := by
  obtain ⟨args,ctx⟩ := h
  obtain ⟨_,pos,_⟩ := ctx.position
  let s := a.frame.slots
  have body := pos.loans.body
  obtain ⟨_,_,⟨_,ls⟩,⟨_,rs,_⟩⟩ := ParallelReturn.site_calls _ _ site gate
  have al := body.arity ls left
  have ar := body.arity rs right
  obtain ⟨lp_,rp_,good⟩ := pos.body.worker gate
  have la := pos.body.align ls left
  have ra := pos.body.align rs right
  have il : Input p (gather s site.left) (add funds outside) (stride p lp) := ctx.prepare typed lp_ la (prepare_empty _ _)
  have ir : Input p (gather s site.right) (add funds outside) (stride p rp) := ctx.prepare typed rp_ ra (prepare_empty _ _)
  have l := State.start plan (Hosted.found left) (by simp [gather,al]) il
  have r := State.start plan (Hosted.found right) (by simp [gather,ar]) ir
  obtain ⟨first,second,exit⟩ := body.launch gate
  rw [show funds = add empty (add empty funds) by rw [OctetLifetime.Counts.empty_add,OctetLifetime.Counts.empty_add]]
  refine .fork (.active l) (.active r) ?_
  intro lt rt xs ys x y
  have same := OctetLifetime.joint first second left right x.1 y.1
  have values := joint (pos.origins.all pos.loans.width typed) left al right ar la ra x.2 y.2
  exact ctx.keep (by simp [suspend,restoreArgs_size,moveArgs_size]) (exit lt rt).symm same
    (Knows.widen (fun i _ => values i) (fun i h x m => good i h x m lt rt))

end Vive.Core.Reference.ByteOrigin
