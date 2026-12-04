-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Read

/-! Each authored arm contributes one case instruction. Its
    first continuation selects the written label; a miss tries
    the following internal arm, stopping at the final arm. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Record Line Result)
open Vive.Core.Syntax.Variants (alternatives matchValue)
open Vive.Source (splitClause)
open Header (Split splitClause_iff)
open Physical.Nominal (Sections sections_iff)
open Types (Each each_iff)
namespace Variant

def labelName (value : String) (base i : Nat) := s!"case of {value} ({base},{i})"

def row (line : Line) (value : String) (base n : Nat) (pair : Arm × Nat) : Line :=
  let ((tag,payload,hit),i) := pair
  let miss := labelName value base (min (i+1) (n-1))
  {line with content := ["case",value,tag] ++ payload ++ ["->",hit,miss]}

def visit (line : Line) (value : String) (base n : Nat) (p : Proc) (pair : Arm × Nat) :=
  {p with labels := (labelName value base pair.2,p.body.size) :: p.labels,
          body := p.body.push (row line value base n pair)}

def compile (p : Proc) (line : Line) (value : String) (arms : List Arm) :=
  arms.zipIdx.foldl (visit line value p.body.size arms.length) p

def appended (p : Proc) (line : Line) (value : String) (arms : List Arm) :=
  arms.zipIdx.map (row line value p.body.size arms.length)

def marks (value : String) (base count : Nat) :=
  (List.range count).map (fun i => (labelName value base i,base+i))

private theorem columns (xs : List (Arm × Nat)) (p : Proc) :
    (xs.foldl (visit line value base n) p).body.toList = p.body.toList ++ xs.map (row line value base n) := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih]; simp [visit]

theorem compiled (p : Proc) (line : Line) (value : String) (arms : List Arm) :
    (compile p line value arms).body.toList = p.body.toList ++ appended p line value arms := columns ..

private theorem destinations (arms : List Arm) (p : Proc) (k : Nat) (sz : p.body.size = base+k) :
    ((arms.zipIdx k).foldl (visit line value base n) p).labels =
      ((List.range' k arms.length).map (fun i => (labelName value base i,base+i))).reverse ++ p.labels := by
  induction arms generalizing p k with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldl_cons,ih _ _ (by simp [visit,sz,Nat.add_assoc])]
    simp [List.range'_succ,visit,sz]

theorem labels (p : Proc) (line : Line) (value : String) (arms : List Arm) :
    (compile p line value arms).labels = (marks value p.body.size arms.length).reverse ++ p.labels := by
  simpa [compile,marks,List.range_eq_range'] using destinations (base:=p.body.size) (line:=line) (value:=value)
    (n:=arms.length) arms p 0 (by simp)

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
