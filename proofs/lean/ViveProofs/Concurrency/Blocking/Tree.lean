-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Actors
import ViveProofs.Concurrency.Routing

/-! # A task tree and the wait checker's actor map

    A parked actor retains the frame just before it handed off
    the two captures. The scheduler keeps the moved frame. The
    projection compares them after removing the handed-off slots.
    Every path lookup agrees, including paths beyond the leaves. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

abbrev State := Progress.World Live

def live (a : Activation) : Live := ⟨a.frame,a.stack⟩

def park (x : Live) (f : Parallel.Site) : Live :=
  ⟨{x.frame with slots := Reference.moveArgs x.frame.slots (f.left.slots ++ f.right.slots)},x.stack⟩

inductive Node where
  | running (a : Live)
  | parked (a : Live) (site : Parallel.Site)
  | done (ok : Bool) (values : Reference.Slots)
  | invalid

def cursor : Cursor Live → Node
  | .run a => .running a
  | .done b a => .done b a.frame.slots
  | .join a =>
    match Parallel.site a.frame.proc a.frame.pc with
    | .ok f => .parked (park a f) f
    | .error _ => .invalid

def mark : Task → Node
  | .active a => .running (live a)
  | .joining a f .. => .parked (live a) f
  | .returned (.returned b xs) .. => .done b xs
  | .returned (.fault _) .. => .invalid

def locate : Actor → Task → Option Node
  | [],t => some (mark t)
  | bit::path,.joining _ _ _ l r => locate path (if bit then l else r)
  | _,_ => none

def path (id : Actor) := id.map (!·)

theorem locate_subtree (key : Actor) (t : Task) :
    locate key t = (Routing.subtree (path key) t).map mark := by
  induction key generalizing t with
  | nil => rfl
  | cons b tail ih => cases t <;> cases b <;> first | rfl | exact ih _

def Aligned (who : Actor) (t : Task) (v : State) :=
  ∀ key, (v.actors.lookup (who ++ key)).map cursor = locate key t

theorem Aligned.root (h : Aligned who t v) : (v.actors.lookup who).map cursor = some (mark t) := by
  simpa only [List.append_nil,locate] using h []

theorem Aligned.child (h : Aligned who (.joining a f cut l r) v) (side : Bool) :
    Aligned (who++[side]) (if side then l else r) v := by
  intro key
  simpa [List.append_assoc,locate] using h (side::key)

theorem Aligned.running (h : Aligned who (.active a) v) : v.actors.lookup who = some (.run (live a)) := by
  have same := h.root
  cases hit : v.actors.lookup who <;> simp only [hit,Option.map,Option.some.injEq,mark] at same
  · contradiction
  rename_i cand
  cases cand <;> simp only [cursor] at same
  case run => cases same; rfl
  case join => split at same <;> contradiction
  case done => contradiction

theorem Aligned.done (h : Aligned who (.returned (.returned ok slots) held banks) v) :
    ∃ x, v.actors.lookup who = some (.done ok x) ∧ x.frame.slots = slots := by
  have same := h.root
  cases hit : v.actors.lookup who <;> simp only [hit,Option.map,Option.some.injEq,mark] at same
  · contradiction
  rename_i cand
  cases cand <;> simp only [cursor] at same
  case run => contradiction
  case join => split at same <;> contradiction
  case done => cases same; exact ⟨_,rfl,rfl⟩

theorem Aligned.parked (h : Aligned who (.joining a f cut l r) v) :
    ∃ x, v.actors.lookup who = some (.join x) ∧ Parallel.site x.frame.proc x.frame.pc = .ok f ∧ park x f = live a := by
  have same := h.root
  cases hit : v.actors.lookup who <;> simp only [hit,Option.map,Option.some.injEq,mark] at same
  · contradiction
  rename_i cand
  cases cand <;> simp only [cursor] at same
  case run => contradiction
  case done => contradiction
  case join =>
    split at same
    · rename_i site known
      obtain ⟨eq,rfl⟩ := Node.parked.inj same
      exact ⟨_,rfl,known,eq⟩
    · contradiction

def Outside (who other : Actor) := ∀ tail, other ≠ who ++ tail

structure Patch (who : Actor) (t : Task) (before after : State) : Prop where
  aligned : Aligned who t after
  stable : ∀ key, Outside who key → after.actors.lookup key = before.actors.lookup key

theorem Aligned.same (ok : Aligned who t v) : Patch who t v v := ⟨ok,fun _ _ => rfl⟩

theorem Outside.member (h : Outside who key) : key ≠ who := by simpa using h []

theorem Outside.child (h : Outside who key) : Outside (who++[side]) key := by
  intro tail
  simpa [List.append_assoc] using h (side::tail)

theorem Outside.parent (who : Actor) (b : Bool) : Outside (who++[b]) who := by
  intro xs ne
  have := congrArg List.length ne
  simp at this

theorem Outside.sibling (who : Actor) (b : Bool) (tail : Actor) : Outside (who++[b]) (who++(!b)::tail) := by
  intro xs
  cases b <;> simp [List.append_assoc]

theorem Patch.child (side : Bool) (root : Aligned who (.joining a f cut l r) v)
    (part : Patch (who++[side]) t v n) :
    Patch who (.joining a f cut (if side then t else l) (if side then r else t)) v n := by
  refine ⟨?_,fun k out => part.stable k out.child⟩
  intro k
  cases k with
  | nil =>
    rw [List.append_nil,part.stable _ (Outside.parent who side)]
    exact root.root
  | cons b tail =>
    by_cases eq : b = side
    · subst b
      cases side <;> simpa [locate,List.append_assoc] using part.aligned tail
    · have out : Outside (who++[side]) (who++b::tail) := by
        cases side <;> cases b <;> first | contradiction | apply Outside.sibling
      rw [part.stable _ out]
      cases side <;> cases b <;> first | contradiction | exact root _

end ViveProofs.Concurrency.Blocking
