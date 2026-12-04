-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Frames

/-!
# Native creation, entry and join events at the selected path

A successful create gives the right trampoline its captured
arguments. The other launch modes select direct execution, serial
fallback, a refusal label or exit 70. A join reads both returned
status codes and the right-side TLS where requested.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

inductive Action where
  | internal
  | create (lease : Lease)
  | enter (lease : Lease) (right : Bool)
  | retire (lease : Lease) (left right : Result)
  | decline (parent : Thread) (site : Fork) (label : String)
  | halt (site : Fork)
  | invalid
  deriving DecidableEq

structure Event where
  path : Path
  action : Action
  deriving DecidableEq

def Action.fatal : Action → Bool
  | .halt _ => true
  | _ => false

def spawn (t : Thread) (owner_ : Option Path) (site : Fork) (w : World) (started : Bool) : Action :=
  match capture (t.activate w) site.right.call with
  | none => .invalid
  | some v =>
    let hold := fun cap => Action.create (rent w ⟨t,site,cap,owner_⟩)
    match site.mode,started with
    | .direct,_ | .fallback,false => hold none
    | .conditional label,false => .decline t site label
    | .required,false => .halt site
    | _,true => hold (some v)

def invoking : Option Task → Option Thread
  | some (.active t .effect) | some (.part t _) => some t
  | _ => none

def choose (s : State) (p : Path) (created : Bool) : Event :=
  let at_ := s.1.locate p
  match at_ with
  | some (.joined scope (.done l ls) (.done r rs)) => ⟨p,.retire (holding s p scope) ⟨l,ls⟩ ⟨r,rs⟩⟩
  | some .queued =>
    match p.getLast?,live s p.dropLast with
    | some side,some key => ⟨p.dropLast,.enter key side⟩
    | _,_ => ⟨p,.invalid⟩
  | _ =>
    match invoking at_,statement at_ with
    | some t,some (.inr (.fork site)) => ⟨p,spawn t (owner s.1 p) site s.2 created⟩
    | _,_ => ⟨p,.internal⟩

def mark (s : State) (pick : Nat × Bool) := choose s (s.1.route pick.1) pick.2

def Lease.resume (held : Lease) (x y : Result) : Thread :=
  let scope := Scope.mk held.saved.parent held.saved.site held.saved.capture ⟨0,0⟩ .effect
  scope.resume x.code x.local_ y.code y.local_

def actualEntry (defs : Definitions) (s : State) (p : Path) (right : Bool) : Option Active := do
  let .joined scope l r ← s.1.locate p | none
  (scope.enter defs s.2 right (if right then l else r)).map Prod.snd

def response (defs : Definitions) (s : State) (e : Event) (z : State) : Bool :=
  let leaf := z.1.locate e.path
  match e.action with
  | .invalid => false
  | .halt _ => decide (z = (.exit 70,s.2))
  | .decline t _ dst => decide (leaf = some (.active {t with frame := {t.frame with next := dst}} .effect) ∧ z.2 = s.2)
  | .internal => !(z.1 matches .exit _)
  | .create h =>
    let init := Scope.mk h.saved.parent h.saved.site h.saved.capture ⟨h.saved.site.pending,0⟩ .effect
    decide (leaf = some (.joined init .queued .queued) ∧ z.2 = s.2)
  | .enter _ side =>
    (actualEntry defs s e.path side).any fun a =>
      decide (z.1.locate (e.path ++ [side]) = some (.active a.toThread .effect) ∧ z.2 = a.world)
  | .retire h l r => decide (leaf = some (.active (h.resume l r) .effect) ∧ z.2 = s.2)

end Vive.C.Service.Body.Scheduling.Threads
