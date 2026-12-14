-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.IR.Program

/-! Checked joined-worker calls and their control-flow edges. -/
namespace Vive.Core.Parallel

structure Arm where
  name : String
  slots : List Nat
  types : List Ty := []

structure Site where
  gate : Nat
  left : Arm
  right : Arm
  leftPC : Nat
  rightYes : Nat
  rightNo : Nat
  both : Nat
  leftOnly : Nat
  rightOnly : Nat
  neither : Nat
  unstarted : Nat
  separate : (left.slots ++ right.slots).Nodup

@[inline] def Site.inside (s : Site) (pc : Nat) : Bool :=
  pc == s.leftPC || pc == s.rightYes || pc == s.rightNo

def Site.continuation (s : Site) (left right : Bool) : Nat :=
  if left then (if right then s.both else s.leftOnly) else (if right then s.rightOnly else s.neither)

def callAt (q : CheckedProc) (pc : Nat) : Result (String × List Ty × List Nat × Nat × Nat) := do
  let some (.step (.call name types slots []) yes no) := q.code[pc]?
    | throw "parallel workers must be named procedures with whole, exclusive arguments"
  return (name, types, slots, yes, no)

/-- Only the gate and its first call may enter the protected
    calls of a dispatch. Both step edges count even for infallible operations. -/
@[inline] def Site.forbidden (s : Site) (pc : Nat) (ins : Instr) :=
  pc != s.gate && pc != s.leftPC &&
    match ins with
    | .step _ y n => s.inside y || s.inside n
    | .jump j => s.inside j
    | .ret _ | .fault => false

def outside (q : CheckedProc) (s : Site) := Analysis.Indexed.anyArray q.code s.forbidden

theorem outside_iff (q : CheckedProc) (s : Site) :
    outside q s ↔ ∃ (pc : Nat) (ins : Instr), q.code[pc]? = some ins ∧ s.forbidden pc ins := by
  rw [outside,Analysis.Indexed.anyArray,←Array.any_toList,Array.toList_zipIdx,List.any_eq_true]
  simp [List.mem_zipIdx_iff_getElem?]
  exact exists_comm

/-- Rewriting instructions preserves the outside-predecessor check when
    each position still gives the same answer for its dispatch. -/
theorem outside_congr {q r : CheckedProc} {s t : Site}
    (h : ∀ pc : Nat, (r.code[pc]?).any (t.forbidden pc) = (q.code[pc]?).any (s.forbidden pc)) :
    outside r t = outside q s := by
  apply Bool.eq_iff_iff.mpr
  rw [outside_iff,outside_iff]
  apply exists_congr
  intro pc
  specialize h pc
  cases a : r.code[pc]? <;> cases b : q.code[pc]? <;> simp_all

/-- Read the ordinary call checker’s four worker exit edges and the separate dispatch edge. -/
def site (q : CheckedProc) (pc : Nat) : Result Site := do
  let some (.step .joinStart leftPC unstarted) := q.code[pc]? | throw "expected parallel dispatch"
  let (left, ls, xs, ry, rn) ← callAt q leftPC
  let (right, ts, ys, both, leftOnly) ← callAt q ry
  let (again, us, zs, rightOnly, neither) ← callAt q rn
  unless right == again && ts == us && ys == zs do throw "parallel exits disagree on the right worker"
  unless [pc, leftPC, ry, rn].Nodup do throw "parallel dispatch overlaps a worker entry"
  if [leftPC, ry, rn].contains 0 then throw "parallel worker call overlaps procedure entry"
  let s : Site ← if h : (xs ++ ys).Nodup then
    pure ⟨pc, ⟨left, xs, ls⟩, ⟨right, ys, ts⟩, leftPC, ry, rn, both, leftOnly, rightOnly, neither, unstarted, h⟩
    else throw "parallel workers require disjoint actual slots"
  if [both,leftOnly,rightOnly,neither].any s.inside ||
      (s.inside unstarted && !(q.decl.body[pc]!.totalFork && unstarted == leftPC)) then
    throw "parallel exit reenters a private worker call"
  if outside q s then throw "parallel worker call has an outside predecessor"
  return s

def hasGate (q : CheckedProc) : Bool := q.code.any fun
  | .step .joinStart .. => true
  | _ => false

def gates (q : CheckedProc) : List Nat := if !hasGate q then [] else
  Analysis.Indexed.filterMapArray q.code fun pc ins => match ins with
    | .step .joinStart .. => some pc
    | _ => none

/-- Ordinary call rewrites leave the three private dispatch nodes intact,
    including the refusal successor of an infallible left worker. -/
def workerCalls (q : CheckedProc) : Std.HashSet Nat := Id.run do
  let mut calls := {}
  for ins in q.code do
    let .step .joinStart left _ := ins | continue
    calls := calls.insert left
    for right in q.code[left]!.successors do calls := calls.insert right
  return calls

end Vive.Core.Parallel
