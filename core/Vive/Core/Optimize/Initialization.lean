-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Initialization.Flow
import Vive.Core.Optimize.Initialization.Observed

namespace Vive.Core.Initialization

open Flow
abbrev Pending := List (Site × Written)
abbrev Seen := Std.HashMap Site Written

/-- Revisit an instruction only when its definite writes decrease. -/
def arriving (prior : Option Written) (now : Written) :=
  match prior with
  | none => some now
  | some old =>
    let common := old.meet now
    if old.size == common.size then none else some common

/-- At an exposure, every word still missing on any path needs a default.
    A literal read only needs its own offset. -/
def expand (lookup : Lookup) (words : Nat) (at_ : Site) (w : Written) (o : Observed) :
    Option (Observed × Pending) :=
  if w.contiguous == words then some (o,[]) else
  match action lookup words at_ with
  | none =>
    let common := o.escapes.elim w (·.meet w)
    if common.size == 0 then none else some ({o with escapes := some common},[])
  | some (.pass next) => some (o,next.map (·,w))
  | some (.read i next) =>
    let o := if w.contains i then o else {o with reads := o.reads.insert i}
    some (o,[(next,w)])
  | some (.write i next) => some (o,[(next,w.write i)])

def walk (lookup : Lookup) (words : Nat) : Nat → Pending → Seen → Observed → Option Observed
  | _, [], _, o => some o
  | 0, _ :: _, _, _ => none
  | fuel+1, (point,w) :: rest, seen, o =>
    match arriving seen[point]? w with
    | none => walk lookup words fuel rest seen o
    | some state =>
      match expand lookup words point state o with
      | none => none
      | some (updated,todo) => walk lookup words fuel (todo ++ rest) (seen.insert point state) updated

def defaults (lookup : Lookup) (fuel words : Nat) (start : Site) : Option ZeroRanges :=
  (walk lookup words fuel [(start,{})] {} {}).bind (·.ranges words)

abbrev Procedures := Thunk (Std.HashMap String CheckedProc)

/-- Local instructions use the current body. Crossing into a helper
    demands the shared procedure index. -/
def resolve (program : Procedures) (p : CheckedProc) : Lookup := fun name =>
  if name == p.decl.name then some p else program.get[name]?

def proposed (program : Procedures) (p : CheckedProc) : Instr → Option ZeroRanges
  | .step (.alloc owner (.lit n)) start _ =>
    if n == 0 then none
    else defaults (resolve program p) (4 * p.code.size + 1) n.toNat ⟨p.decl.name,start,owner,[]⟩
  | _ => none

def collect (program : Procedures) (p : CheckedProc) (pc : Nat) (out : Plan) : Plan :=
  if h : pc < p.code.size then
    let next := match proposed program p p.code[pc] with
      | none => out
      | some ranges => out.insert pc ranges
    collect program p (pc+1) next
  else out
termination_by p.code.size-pc

/-- Each entry lists the original default words that still need a physical
    store. Unlisted sites retain the original allocator and zero policy. -/
def select (program : Procedures) (p : CheckedProc) : Plan := collect program p 0 {}

end Vive.Core.Initialization
