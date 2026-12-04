-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Frame

/-! Labels, member calls, and dispatch tables recovered from the
recursive destructor. Each descent needs a unique return label,
and its child must dispatch the saved ticket to that label. -/
namespace Vive.C.Resources.Threaded

inductive Act where
  | drop (elem : String) (path : Path) (callee : String)
  | descend (site : Site)
  deriving Repr,DecidableEq

def Act.place : Act → String × Path
  | .drop t i _ => (t,i)
  | .descend site => (site.elem,site.path)

def Act.site? : Act → Option Site
  | .drop .. => none
  | .descend s => some s

inductive Clause where
  | plain (part : Act)
  | tagged (elem : String) (path : Path) (tag : Nat) (body : List Act)
  deriving Repr,DecidableEq

def Clause.parts : Clause → List Act
  | .plain a => [a]
  | .tagged _ _ _ ops => ops

def Clause.path : Clause → Path
  | .plain a => a.place.2
  | .tagged _ path _ _ => path

structure Loop where
  mode : Mode
  actions : List Clause
  dispatch : List Nat
  deriving Repr,DecidableEq

def Loop.parts (s : Loop) := s.actions.flatMap Clause.parts
def Loop.sites (s : Loop) := s.parts.filterMap Act.site?

structure Program where
  name : String
  loops : List Loop
  deriving Repr,DecidableEq

def Program.sites (p : Program) := p.loops.flatMap Loop.sites

def Program.returns (p : Program) (e : Site) := do
  let s ← p.loops[e.target]?
  s.dispatch[e.ticket]?

def Program.closed (p : Program) :=
  decide ((p.sites.map (·.pc)).Nodup) && p.sites.all fun e => p.returns e == some e.pc

theorem Program.destination {p : Program} (ok_ : p.closed) (used : e ∈ p.sites) :
    ∃ child, p.loops[e.target]? = some child ∧ child.dispatch[e.ticket]? = some e.pc := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp ok_
  have result := eq_of_beq (List.all_eq_true.mp ok _ used)
  exact Option.bind_eq_some.mp result

end Vive.C.Resources.Threaded
