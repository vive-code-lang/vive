-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language

/-! Histories for the erased scheduler machine. An observer labels attempts
at primitives using their operands and environment. A library can establish
a history invariant for every finite schedule by proving a local rule for
each possible wait and each completed primitive. -/

namespace ViveProofs.Protocols.History

open Vive.Language

variable {Op X Cut E Event G : Type}

/-- Find the primitive and its local state under this schedule path.
A ready call return or join consumes its own turn. -/
def selected (p : Image Op Cut) (path : List Bool) : Machine X Cut → Option (Op × X)
  | .active f pc x => match fetch p f pc with
    | some (.step op ..) => some (op, x)
    | _ => none
  | .returned .. => none
  | .calling _ _ _ _ _ child =>
    if child.result?.isSome then none else selected p path child
  | .joining _ _ _ _ left right =>
    if (left.results right).isSome then none
    else if path.head? == some false then selected p path.tail right
    else selected p path.tail left

def mark (observe : Op → X → E → Option Event) (p : Image Op Cut)
    (turn : Turn E) (s : Machine X Cut) : Option Event :=
  (selected p turn.path s).bind fun (op, x) => observe op x turn.env

/-- The chronological observations on successful scheduler steps, including
turns in which a primitive waits. A raw fault ends the history. -/
def events (rt : Runtime X Op Cut E G) (observe : Op → X → E → Option Event)
    (p : Image Op Cut) (s : Machine X Cut) (g : G) : List (Turn E) → List Event
  | [] => []
  | turn :: turns => match step rt p turn s g with
    | none => []
    | some (t, h) => (mark observe p turn s).toList ++ events rt observe p t h turns

variable {rt : Runtime X Op Cut E G} {observe : Op → X → E → Option Event}

/-- Resuming from a completed prefix appends exactly the observations of
the resumed schedule. -/
theorem events_append (ran : run rt image s g xs = some (t, h)) (ys : List (Turn E)) :
    events rt observe image s g (xs ++ ys) =
      events rt observe image s g xs ++ events rt observe image t h ys := by
  induction xs generalizing s g with
  | nil => cases ran; rfl
  | cons turn tail ih =>
    obtain ⟨⟨u, v⟩, one, rest⟩ := Option.bind_eq_some.mp ran
    simp only [List.cons_append, events, one, ih rest, List.append_assoc]

/-- Local obligations for explaining the change in shared state by the
observation on this turn. -/
structure Records (rt : Runtime X Op Cut E G) (observe : Op → X → E → Option Event)
    (reaction : Option Event → G → G → Prop) : Prop where
  silent : ∀ g, reaction none g g
  wait : ∀ {op x g e}, rt.prim op x g e = some .wait → reaction (observe op x e) g g
  next : ∀ {op x g e b y h},
    rt.prim op x g e = some (.next b y h) → reaction (observe op x e) g h

variable {reaction : Option Event → G → G → Prop}

/-- Primitive obligations suffice under arbitrarily nested calls and forks. -/
theorem Records.step (records : Records rt observe reaction)
    (ran : Vive.Language.step rt image turn s g = some (t, h)) :
    reaction (mark observe image turn s) g h := by
  induction s generalizing turn t h with
  | active f pc x =>
    obtain ⟨i, found, dispatch⟩ := Option.bind_eq_some.mp ran
    simp only [mark, selected, found]
    cases i with
    | step op yes no =>
      obtain ⟨eff, raw, done⟩ := Option.bind_eq_some.mp dispatch
      cases eff with
      | wait => cases done; exact records.wait raw
      | next b y z => cases done; exact records.next raw
    | jump | branch | ret | tail => cases dispatch; exact records.silent _
    | call | fork =>
      obtain ⟨⟨_, _⟩, _, done⟩ := Option.bind_eq_some.mp dispatch
      cases done
      exact records.silent _
  | returned => cases ran; exact records.silent _
  | calling f yes no k frame child ih =>
    cases ready : child.result? with
    | some pair =>
      obtain ⟨_, _⟩ := pair
      simp only [Vive.Language.step, ready] at ran
      obtain ⟨_, _, done⟩ := Option.bind_eq_some.mp ran
      cases done
      simpa [mark, selected, ready] using records.silent _
    | none =>
      simp only [Vive.Language.step, ready] at ran
      obtain ⟨⟨_, _⟩, one, done⟩ := Option.bind_eq_some.mp ran
      cases done
      simpa [mark, selected, ready] using ih one
  | joining f yes no k left right il ir =>
    cases ready : left.results right with
    | some pair =>
      obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := pair
      simp only [Vive.Language.step, ready] at ran
      obtain ⟨_, _, done⟩ := Option.bind_eq_some.mp ran
      cases done
      simpa [mark, selected, ready] using records.silent _
    | none =>
      simp only [Vive.Language.step, ready] at ran
      split at ran <;> rename_i dir <;>
        obtain ⟨⟨_, _⟩, one, done⟩ := Option.bind_eq_some.mp ran <;> cases done
      · simpa [mark, selected, ready, dir] using ir one
      · simpa [mark, selected, ready, dir] using il one

/-- A history invariant closed under the library's reactions and the
successor world invariant holds after any finite run of a certified tree. -/
theorem Records.invariant (records : Records rt observe reaction)
    (law : Laws r rt m) (verified : check r p = true)
    (typed : Typed r m p d g outs s) (world : m.world g)
    {P : List Event → G → Prop} (init : P [] g)
    (advance : ∀ {seen event g h}, P seen g → reaction event g h →
      m.world h → P (seen ++ event.toList) h)
    (ran : run rt (erase p) s g turns = some (t,h)) :
    P (events rt observe (erase p) s g turns) h := by
  suffices aux : ∀ seen, P seen g → P (seen ++ events rt observe (erase p) s g turns) h from
    aux [] init
  clear init
  induction turns generalizing s g with
  | nil =>
    cases ran
    simp [events]
  | cons turn tail ih =>
    intro seen holds
    obtain ⟨⟨u, v⟩, one, rest⟩ := Option.bind_eq_some.mp ran
    obtain ⟨u', v', single, ty, valid⟩ := prefixes law verified typed world [turn]
    simp only [run, one, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at single
    obtain ⟨rfl, rfl⟩ := single
    simpa only [events, one, List.append_assoc] using
      ih ty valid rest _ (advance holds (records.step one) valid)

end ViveProofs.Protocols.History
