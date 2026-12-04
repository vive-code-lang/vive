-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Routing

/-!
# Worker subtrees parked during one selection

At each parallel join the sibling of the selected side is parked.
A serial fallback invokes its children in sequence. Its outer
parallel siblings stay parked across these calls.
-/
namespace Vive.C.Service.Body.Scheduling

structure Peer where
  scope : Scope
  right : Bool
  task : Task

private def park (s : Scope) (right : Bool) (t : Task) (rest : List Peer) :=
  if s.parallel then {scope := s,right,task := t} :: rest else rest

def Task.peers (tick : Nat) : Task → List Peer
  | .joined s l r =>
    if s.pickLeft l r tick then park s true r (l.peers (tick/2))
    else park s false l (r.peers (tick/2))
  | _ => []

theorem Task.right_parked (live : s.parallel) (pick : s.pickLeft l r tick) :
    ⟨s,true,r⟩ ∈ (Task.joined s l r).peers tick := by simp [peers,pick,park,live]

theorem Task.left_parked (live : s.parallel) (pick : s.pickLeft l r tick = false) :
    ⟨s,false,l⟩ ∈ (Task.joined s l r).peers tick := by simp [peers,pick,park,live]

theorem Task.nested (parked : peer ∈ (if s.pickLeft l r tick then l else r).peers (tick/2)) :
    peer ∈ (Task.joined s l r).peers tick := by
  cases at_ : s.pickLeft l r tick <;> cases live : s.parallel <;> simp_all [peers,park]

abbrev Path := List Bool

private def combine : Task → Task → Bool
  | .done .., .done .. | .exit .., _ | _, .exit .. => true
  | _, _ => false

/-- Address of the selected scope, or of the leaf taking the turn. -/
def Task.route (tick : Nat) : Task → Path
  | .joined s l r =>
    if combine l r then []
    else if s.pickLeft l r tick then false :: l.route (tick/2)
    else true :: r.route (tick/2)
  | _ => []

def Task.locate : Task → Path → Option Task
  | task, [] => some task
  | .joined _ left right, b::bs => (if b then right else left).locate bs
  | _, _ => none

end Vive.C.Service.Body.Scheduling
