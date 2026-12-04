-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Inputs
import Vive.C.Service.Body.Scheduling.Selectors

/-!
# Publication calls in one selected C effect

At effect granularity a turn executes one statement from the actual
parsed block. The lane follows the choices of the enclosing pthread
scopes. A suspended acquire is retried on its original lane.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

inductive Command where
  | ordinary
  | publish (value : Nat)
  | acquire
  | read
  deriving DecidableEq, Repr

private def last : Last → Command
  | .test (.publish value) .. => .publish value
  | .test .acquire .. => .acquire
  | _ => .ordinary

private def head (b : Block) : Command :=
  match b.before with
  | .readPublication :: _ => .read
  | [] => last b.last
  | _ => .ordinary

def operation : Option Task → Command
  | some (.active t .effect) => (t.fetch.map head).getD .ordinary
  | some (.part _ b) => head b
  | some (.blocked _ op .effect) => last op
  | _ => .ordinary

structure Mark where
  lane : Path
  cmd : Command
  before : Runtime.Publication
  deriving DecidableEq

def mark (s : State) (tick : Nat) : Mark :=
  let lane := s.1.route tick
  ⟨lane,operation (s.1.locate lane),snapshot s.2⟩

def Mark.next (e : Mark) : Runtime.Publication :=
  let p := e.before
  match e.cmd with
  | .publish n =>
    if p.count < 7 then
      {p with count := p.count+1, first := if p.count = 0 then some n else p.first}
    else p
  | .read => {p with observed := p.first}
  | _ => p

def Mark.wake (e : Mark) : Option Nat :=
  match e.cmd with
  | .publish n => if e.before.count = 0 then some n else none
  | _ => none

def Mark.acquired (e : Mark) : Option Nat := if e.cmd = .acquire then e.before.first else none

def Mark.observed (e : Mark) : Option Nat := if e.cmd = .read then e.before.first else none

def readers (s : State) : List Path :=
  s.1.selectors.filterMap fun i =>
    let e := mark s i
    if e.cmd = .read then some e.lane else none

def waiting : Task → Nat
  | .blocked _ (.test .acquire ..) _ => 1
  | .joined _ l r => waiting l + waiting r
  | _ => 0

theorem marked (s : State) (i : Nat) :
    ∃ j ∈ s.1.selectors, visit defs j started s.2 s.1 = visit defs i started s.2 s.1 ∧ mark s j = mark s i := by
  obtain ⟨j,in_,takes,_,path⟩ := representative_path (defs := defs) (started := started) (w := s.2) s.1 i
  exact ⟨j,in_,takes,by simp only [mark,path]⟩

theorem reader (isRead : (mark s i).cmd = .read) : (mark s i).lane ∈ readers s := by
  obtain ⟨j,mem,_,eq⟩ := marked (defs := []) (started := true) s i
  exact List.mem_filterMap.mpr ⟨j,mem,by simp [eq,isRead]⟩

end Vive.C.Service.Body.Scheduling.Publishing
