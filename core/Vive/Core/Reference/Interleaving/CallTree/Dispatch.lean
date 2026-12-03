-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Invert
import Vive.Core.Reference.Interleaving.CallTree.Pending

/-! Follow a dispatch in a projected call tree. A launch visits
    both children on their original inputs, restoring the
    disjoint result cells before the parent continues. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

variable {f : Frame} {gate : Parallel.Site} {left right : CheckedProc}

def SilentGate (o : Observe α) := ∀ s m out, o.operation .joinStart s m out = []

private theorem preserved (act : Change policy decl s m .joinStart out) : out.slots = s := by
  cases act with
  | value h => cases h; rfl
  | denied _ => rfl
  | scheduled h _ => cases h; rfl

def Joined (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy)
    (f : Frame) (gate : Parallel.Site) (left right : CheckedProc) (log : List α) (tag : Bool) (out : Slots) :=
  ∃ xs ys a b l r merged zs, log = merged ++ zs ∧
    Eval o d p policy (Machine.frame left (gather f.slots gate.left)) xs a l ∧
    Eval o d p policy (Machine.frame right (gather f.slots gate.right)) ys b r ∧
    Interleave xs ys merged ∧ Eval o d p policy (merge (save f gate) gate a l b r) zs tag out

variable (loc : Parallel.site f.proc f.pc = .ok gate)
  (lp : Machine.findProc p gate.left.name = .ok left) (rp : Machine.findProc p gate.right.name = .ok right)
  (lh : left.decl.nativeLeaf = none) (rh : right.decl.nativeLeaf = none)
include loc lp rp lh rh

private theorem successive (h : Eval o d p policy {f with pc := gate.leftPC} log tag out) :
    Joined o d p policy f gate left right log tag out := by
  obtain ⟨_,_,⟨_,fst⟩,⟨ts,y,n⟩⟩ := ParallelReturn.site_calls _ _ _ loc
  obtain ⟨xs,rest,a,l,rfl,child,more⟩ := h.invoked fst (values := gather f.slots gate.left) (parents := []) rfl lp lh
  let mid := resume {f with pc := gate.leftPC} gate.left.slots [] gate.rightYes gate.rightNo a l
  let on := gate.continuation a
  have call_ : mid.proc.code[mid.pc]? = some (.step (.call gate.right.name ts gate.right.slots []) (on true) (on false)) := by
    cases a <;> assumption
  have arguments : prepareCall mid.slots gate.right.slots [] = .ok (some (gather f.slots gate.right,[])) := by
    rw [←gather_right gate f.slots l]; rfl
  obtain ⟨ys,zs,b,r,rfl,other,tail⟩ := more.invoked call_ arguments rp rh
  refine ⟨xs,ys,a,b,l,r,xs ++ ys,zs,(List.append_assoc ..).symm,child,other,?_,?_⟩
  · simpa using interleave_left (interleave_right .nil ys) xs
  · simp only [merge,save,ParallelReturn.joined_slots]
    cases b <;> exact tail

theorem Eval.dispatched (silent : SilentGate o) (h : Eval o d p policy f log tag out) :
    Eval o d p policy {f with pc := gate.unstarted} log tag out ∨ Joined o d p policy f gate left right log tag out := by
  obtain ⟨_,here,_⟩ := ParallelReturn.site_calls _ _ _ loc
  cases h with
  | op site act tail =>
    rw [hit here] at site
    cases site
    simp only [silent _ _ _,List.nil_append]
    simp only [next,preserved act] at tail
    split at tail
    · exact .inr (successive loc lp rp lh rh tail)
    · exact .inl tail
  | fork site left_ right_ a b pair tail =>
    cases loc.symm.trans site
    cases lp.symm.trans left_
    cases rp.symm.trans right_
    exact .inr ⟨_,_,_,_,_,_,_,_,rfl,a,b,pair,tail⟩
  | ret site | jump site _ | refused site _ _ | call site _ _ _ _ _ | foreign site _ _ _ _ _ => cases here.symm.trans site

end Vive.Core.Reference.Interleaving.CallTree
