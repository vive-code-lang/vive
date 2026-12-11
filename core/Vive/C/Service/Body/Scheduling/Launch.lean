-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Tasks

/-!
# Entering a launched worker

The parent first evaluates the right frame initializer. If a thread starts,
its pending entry may be selected before or after its peer. The first
selected invocation that claims the shared descriptor reserves the entire
range. Subsequent calls use the current global counter.
-/
namespace Vive.C.Service.Body.Scheduling

open Vive.C.Service.Banks (Pair)
open Vive.C.Service.Banks.Calling (Start)

def launch (a : Active) (s : Fork) (started : Bool) (g : Granularity) : Option State := do
  let right ← capture a s.right.call
  if !started then
    match s.mode with
    | .conditional dst => return bootAt g {a with frame := {a.frame with next := dst}}
    | .required => return (.exit 70,a.world)
    | _ => pure ()
  let parallel := started && s.mode != .direct
  let scope := Scope.mk a.toThread s (if parallel then some right else none) ⟨s.pending,0⟩ g
  return (.joined scope .queued .queued,a.world)

private def localFor (s : Scope) (right : Bool) (other : Task) : Option Local := do
  if !right || s.site.channel then return s.parent.seen
  if s.parallel then return {}
  let .done _ seen := other | none
  return seen

def reservation (how : Start) (pair : Pair) (next : UInt64) : Option UInt64 × Pair × UInt64 :=
  match how with
  | .direct => (none,pair,next)
  | .claim =>
    let (claimed,after) := pair.claim next
    (none,claimed,after)
  | .reserved offset =>
    let (claimed,after) := pair.claim next
    (some (claimed.first + (offset.getD 0).toUInt64),claimed,after)

/-- Return the reservation and the new child. Entry does not replace
    the parked caller, creation site or scheduling granularity. -/
def Scope.enter (scope : Scope) (defs : Definitions) (w : World) (right : Bool)
    (peer : Task) : Option (Pair × Active) := do
  let arm := if right then scope.site.right else scope.site.left
  let captured ← match right,scope.right with
    | true,some c => some c
    | _,_ => capture (scope.parent.activate w) arm.call
  let seen ← localFor scope right peer
  let (base,claimed,after) := reservation arm.start scope.pair w.nextBank
  if base.isSome then guard (← find? defs arm.call.symbol).reserved
  let child ← defs.bindArgs arm.call.symbol {w with nextBank := after} captured.args captured.banks base seen
  return (claimed,child)

def Scope.rightInput (defs : Definitions) (scope : Scope) (w : World) (c : Captured) :=
  let arm := scope.site.right
  let r := reservation arm.start scope.pair w.nextBank
  let local_ := if scope.site.channel then scope.parent.seen else {}
  defs.bindArgs arm.call.symbol {w with nextBank := r.2.2} c.args c.banks r.1 local_

theorem Scope.captured_right {scope : Scope} (h : scope.enter defs w true peer = some (next,a)) (captured : scope.right = some c) :
    rightInput defs scope w c = some a := by
  have seen : localFor scope true peer = some (if scope.site.channel then scope.parent.seen else {}) := by
    cases yes : scope.site.channel <;> simp [localFor,yes,Scope.parallel,captured]
  unfold Scope.enter at h
  simp only [captured,if_true,seen,bind,Option.bind,pure] at h
  unfold rightInput
  dsimp only
  generalize reservation scope.site.right.start scope.pair w.nextBank = plan at *
  rcases plan with ⟨base,pair,after⟩
  dsimp only at *
  cases base
  · obtain ⟨child,ok,paired⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj paired
    exact ok
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨child,ok,paired⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj paired
    exact ok

end Vive.C.Service.Body.Scheduling
