-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Cursor
import Vive.Analysis.Reachable.Fold

namespace Vive.Core.Loops.Storage.Cursor
open Analysis.Reachable

/-! After a successful sparse borrow, the directory has a word for the
    next link. Loading it early overlaps that read with the key comparison.
    Follow each path up to the next lookup. Its cursor must be the address
    computed from this very borrow, even if the former index is now dead. -/

abbrev Rows := Array (Option Row)

inductive Carry
  | index | address | lost
  deriving DecidableEq, Hashable, Inhabited

def Carry.home (q : Probe) : Carry → Nat
  | .index => q.index
  | _ => q.predecessor

def Carry.sum (q : Probe) (fs : Row) : Op → Bool
  | .bin .add d x y =>
    d == q.predecessor && ((fs.arg .heads x && decide (y = (.reg q.index : Arg))) ||
                           (fs.arg .heads y && decide (x = (.reg q.index : Arg))))
  | _ => false

def Carry.advance (q : Probe) (fs : Row) (k : Carry) (ok : Bool) (op : Op) : Carry :=
  if k == .index && sum q fs op then .address
  else if (ScalarInputs.written ok op).any (!·.contains (k.home q)) then k else .lost

def Carry.edges (p : CheckedProc) (q : Probe) (rows : Rows) (point : Nat × Carry) :
    Result (List (Nat × Carry)) :=
  let (pc,k) := point
  let fs := (rows[pc]?).join.getD []
  .ok (if pc == q.metadata then [] else (p.code[pc]?).elim [] fun ins =>
    ins.mapEdges k (k.advance q fs))

def queued (p : CheckedProc) (q : Probe) (rows : Rows) : Bool :=
  match p.code[q.cell]?,p.code[q.metadata]? with
  | some (.step (.borrowCell dst storage (.reg i)) yes _),some (.step (.load _ _ (.reg j)) ..) =>
    let fs := (rows[q.cell]?).join.getD []
    i == q.index && j == q.predecessor && dst != i && j < p.decl.slots.length &&
      fs.has q.root .root && fs.has storage .cells &&
      (reachableFromRoots [(yes,Carry.index)] (Carry.edges p q rows)).toOption.any fun path =>
        path.all fun (pc,k) => pc != q.metadata || k == .address
  | _,_ => false

def carries (p : CheckedProc) (q : Probe) := (solve p q).any (queued p q)

structure Plan (p : CheckedProc) (q : Probe) where
  linkedIndex : Bool
  readAhead : Bool
  fits : checked p q linkedIndex
  next : readAhead = carries p q

/-- The directory bound and the origin of the linked index are separate
    conclusions of one analysis. A missing index fact still permits the
    directory guard. Neither conclusion asserts cell occupancy. -/
def certify? (p : CheckedProc) (q : Probe) : Option (Plan p q) :=
  match found : solve p q with
  | none => none
  | some rows =>
    if good : (rows[q.metadata]?).join.any fun fs => (p.code[q.metadata]?).any (reads fs) then
      let link := (rows[q.cell]?).join.any fun fs => (p.code[q.cell]?).any (borrows fs)
      some ⟨link,queued p q rows,
        by simp only [checked,found,Option.any_some,good,Bool.true_and]; simp [link],
        by simp [carries,found]⟩
    else none

end Vive.Core.Loops.Storage.Cursor

