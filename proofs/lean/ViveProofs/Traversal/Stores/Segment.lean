-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Stores.Worker
import Vive.Core.Reference.Interleaving.Closed
import Vive.Core.Reference.Interleaving.Backing
import Vive.ScopedTraversal

/-! Project a contiguous part of any successful scheduler history,
    beginning with a worker at the loop guard. Stop at its first exhausted
    guard or the end of the available history. During this interval any
    number of unrelated turns can alter the shared memory. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Scheduling
open ViveProofs.Concurrency.Routing
open Scheduler (Task World Activation)
open Vive.Runtime.Service (RunOptions)

def Preserved (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (view : ByteView) (t : Task) (w : World) :=
  ∀ {ticks u z}, Schedule.run p cfg policy t w ticks = .ok (u,z) → clean u ∧ valid z.memory view

theorem Preserved.after (safe : Preserved p cfg policy view t w)
    (run : Schedule.run p cfg policy t w ticks = .ok (u,z)) : Preserved p cfg policy view u z := by
  intro more last mem ran
  apply safe (ticks := ticks ++ more)
  rw [Schedule.run_append,run]
  exact ran

theorem rooted {scope : Hosted.Certificate source p name} {w : World}
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (grants : Hosted.permissions p scope.frame.names) (init : valid w.memory v) :
    Preserved p cfg policy v (Execution.start scope.proc args banks) w := by
  intro ticks last mem run
  have answers : Hosted.Respondent p scope.frame.names Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have replay := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) run
  have live := (Hosted.prefixes (c := scope) typed answers replay).1.visits scope.control
  exact ⟨activeTree live,(Hosted.protectedBytes (c := scope) typed grants answers replay v init).1⟩

variable {loop : Loop q head}

theorem Point.turn {w : World} (h : Point loop v b n a i false) (safe : clean t) (before : valid w.memory v)
    (here : subtree path t = some (.active a)) (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    ∃ next j last, subtree path u = some (.active next) ∧ Point loop v b n next j last ∧ i ≤ j ∧
      (sample ((action tick t).bind (label path)) (read path (snapshot u)) z.memory).toList = expected v b i j := by
  rcases route safe here ran with ⟨parked,miss⟩ | ⟨child,placed,move,hit⟩
  · exact ⟨a,i,false,parked,h,Nat.le_refl i,by simp [miss,sample]⟩
  · obtain ⟨next,after,j,last,took,nextPoint,le,emits⟩ := h.step (p := p) (cfg := cfg) (policy := policy) before
    cases move.symm.trans took
    exact ⟨next,j,last,placed,nextPoint,le,by rwa [hit,read_snapshot placed]⟩

/-- Each turn of the segment starts at a nonterminal point, including
    turns in siblings. Its last turn may exhaust the guard. -/
inductive Segment (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (path : List Bool) (loop : Loop q head)
    (v : ByteView) (b : UInt8) (n : Nat) : Task → World → Nat → List Nat → Task → World → Nat → Bool → Prop where
  | stop (here : subtree path t = some (.active a)) (point : Point loop v b n a i last) :
      Segment p cfg policy path loop v b n t w i [] t w i last
  | next (here : subtree path t = some (.active a)) (point : Point loop v b n a i false)
      (moved : Scheduler.step p cfg policy tick w t = .ok (u,z)) (le : i ≤ j)
      (emits : (sample ((action tick t).bind (label path)) (read path (snapshot u)) z.memory).toList = expected v b i j)
      (tail : Segment p cfg policy path loop v b n u z j ticks end_ after k last) :
      Segment p cfg policy path loop v b n t w i (tick::ticks) end_ after k last

theorem Segment.ran (seg : Segment p cfg policy path loop v b n t w i ticks u z j last) :
    Schedule.run p cfg policy t w ticks = .ok (u,z) := by
  induction seg with
  | stop => rfl
  | next _ _ move _ _ _ ih => rw [Schedule.run,move]; exact ih

theorem Segment.placed (seg : Segment p cfg policy path loop v b n t w i ticks u z j last) :
    ∃ a, subtree path u = some (.active a) ∧ Point loop v b n a j last := by
  induction seg with
  | stop here point => exact ⟨_,here,point⟩
  | next _ _ _ _ _ _ ih => exact ih

theorem Segment.writes (seg : Segment p cfg policy path loop v b n t w i ticks u z j last) :
    i ≤ j ∧ log p cfg policy path t w ticks = expected v b i j := by
  induction seg with
  | stop => simp [log,trace]
  | next _ _ move le emits _ ih =>
    exact ⟨Nat.le_trans le ih.1,by rw [log_cons move,emits,ih.2,expected_append le ih.1]⟩

theorem Point.segment (point : Point loop v b n a i last) (safe : Preserved p cfg policy v t w)
    (placed : subtree path t = some (.active a)) (run : Schedule.run p cfg policy t w ticks = .ok (u,z)) :
    ∃ before rest end_ after j finished, ticks = before ++ rest ∧
      Segment p cfg policy path loop v b n t w i before end_ after j finished ∧ (finished = true ∨ rest = []) := by
  induction ticks generalizing t w a i last with
  | nil => exact ⟨[],[],t,w,i,last,rfl,.stop placed point,.inr rfl⟩
  | cons tick tail ih =>
    cases last
    · obtain ⟨⟨child,mid⟩,move,more⟩ := Result.bind_ok run
      obtain ⟨live,mem⟩ := safe (ticks := []) rfl
      obtain ⟨_,_,_,atChild,phase,le,emits⟩ := point.turn live mem placed move
      have held : Preserved p cfg policy v child mid := safe.after (ticks := [tick]) (by rw [Schedule.run,move]; rfl)
      obtain ⟨xs,ys,s,m,k,finished,split,span,stop⟩ := ih phase held atChild more
      exact ⟨tick::xs,ys,s,m,k,finished,congrArg (tick :: ·) split,.next placed point move le emits span,stop⟩
    · exact ⟨[],tick::tail,t,w,i,true,rfl,.stop placed point,.inl rfl⟩

theorem Point.completed (point : Point loop v b n a i last) (safe : Preserved p cfg policy v t w)
    (placed : subtree path t = some (.active a))
    (run : Schedule.run p cfg policy t w ticks = .ok (.returned result_ slots bank_,endWorld)) :
    ∃ before rest end_ after, ticks = before ++ rest ∧ Segment p cfg policy path loop v b n t w i before end_ after n true := by
  obtain ⟨xs,ys,s,m,k,finished,split,span,stop⟩ := point.segment safe placed run
  obtain ⟨actor,loc,phase⟩ := span.placed
  rcases stop with rfl | rfl
  · rw [phase.exhausted.2] at span
    exact ⟨xs,ys,s,m,split,span⟩
  · rw [split,List.append_nil,span.ran] at run
    cases run
    cases path <;> simp [subtree] at loc

theorem Segment.visits (seg : Segment p cfg policy path loop v b n t w i ticks u z j last) :
    Vive.ScopedTraversal.Visits width i (j-i) ((log p cfg policy path t w ticks).map Write.index) := by
  rw [seg.writes.2,expected,List.map_map]
  change Vive.ScopedTraversal.Visits width i (j-i) ((List.range' i (j-i)).map id)
  rw [List.map_id,List.range'_eq_map_range]
  exact .serial i (j-i)

end ViveProofs.Traversal.Stores
