-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Runtime
import Vive.System.Row
import Vive.SystemViewCheck

/-! Run a view program over the selected bank. Each fork alternates
the two child traces, starting from the side chosen by the environment. -/

namespace Vive.System

open Vive.Memory

def weave (rightFirst : Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if rightFirst then y :: x :: weave rightFirst xs ys else x :: y :: weave rightFirst xs ys

def viewTrace (p : Program) (l : Loan) (choice : Bool) : List Event :=
  match p with
  | .skip => []
  | .access op => [op.erase l]
  | .seq p q => viewTrace p l choice ++ viewTrace q l choice
  | .fork a p b q => weave choice (viewTrace p a choice) (viewTrace q b choice)

def readCells (cells : Array Word) (a : Address) : Nat :=
  if a.1 = 0 then (cells[a.2]?.getD 0).toNat else 0

/-- Memory's events store natural literals. At the row boundary, conversion to
    a machine word reduces modulo 2^64. Loads cannot branch in this fragment. -/
def materialize (size : Nat) (mem : Store) : Array Word :=
  Array.ofFn fun i : Fin size => UInt64.ofNat (mem (0, i.val))

def runView? (p : Program) (r : Row) (choice : Bool) : Option Row :=
  match r.val with
  | .owner epoch cells =>
    if p.checkRoot #[cells.size] (rootView cells.size) then
      (Memory.run? #[cells.size] (readCells cells) (viewTrace p (rootView cells.size) choice)).map
        (fun mem => {r with val := .owner epoch (materialize cells.size mem)})
    else none
  | _ => none

end Vive.System
