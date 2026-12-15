-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Frame
import Vive.Identifier.Distinct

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
  | nullable (elem : String) (path : Path) (tag : Nat) (body : List Act)
  | tagged (elem : String) (path : Path) (tag : Nat) (body : List Act)
  deriving Repr,DecidableEq

def Clause.parts : Clause → List Act
  | .plain a => [a]
  | .nullable _ _ _ ops | .tagged _ _ _ ops => ops

def Clause.path : Clause → Path
  | .plain a => a.place.2
  | .nullable _ path _ _ | .tagged _ path _ _ => path

structure Loop where
  mode : Mode
  actions : List Clause
  dispatch : List Nat
  deriving Repr,DecidableEq

def Loop.safe (s : Loop) := match s.mode with
  | .cell _ n => decide (n = max 1 s.dispatch.length ∧ n < 2^64)
  | _ => true

theorem Loop.zero (s : Loop) (ok : s.safe) : s.mode.accepts 0 := by
  cases eq : s.mode <;> simp [Mode.accepts]
  simp [safe,eq] at ok
  omega

theorem Loop.allowed (s : Loop) (ok : s.safe) (key : s.dispatch[i]? = some pc) : s.mode.accepts i := by
  have bound := (List.getElem?_eq_some_iff.mp key).1
  cases eq : s.mode <;> simp [Mode.accepts]
  simp [safe,eq] at ok
  omega

def Loop.parts (s : Loop) := s.actions.flatMap Clause.parts
def Loop.sites (s : Loop) := s.parts.filterMap Act.site?

structure Program where
  name : String
  loops : List Loop
  deriving Repr,DecidableEq

def Program.sites (p : Program) := p.loops.flatMap Loop.sites

attribute [local instance] decideDistinct

def Program.closed (p : Program) :=
  let sites := p.sites
  let dispatch := p.loops.toArray.map (·.dispatch.toArray)
  p.loops.all Loop.safe && decide ((sites.map (·.pc)).Nodup) &&
    sites.all fun e => dispatch[e.target]?.bind (·[e.ticket]?) == some e.pc

theorem Program.safe {p : Program} (ok : p.closed) (stage : s ∈ p.loops) : s.safe := by
  have a := (Bool.and_eq_true_iff.mp ok).1
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).1 _ stage

theorem Program.destination {p : Program} (ok_ : p.closed) (used : e ∈ p.sites) :
    ∃ child, p.loops[e.target]? = some child ∧ child.dispatch[e.ticket]? = some e.pc := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp ok_
  have result := eq_of_beq (List.all_eq_true.mp ok _ used)
  simp only [Array.getElem?_map,Option.bind_map] at result
  simpa using Option.bind_eq_some.mp result

end Vive.C.Resources.Threaded
