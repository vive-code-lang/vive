-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Kernel

namespace Vive.Core.Reference.Library.Search
open Machine

/-- The Core binary search worker reports a miss on its ordinary refusal
    exit. Surface find represents both outcomes in its Search result. -/
inductive Query where
  | bound (side : Side)
  | binary | find | bounds | position | interval
  deriving DecidableEq, Repr

def Query.width : Query → Nat
  | .bound _ | .binary => 1
  | .find | .position => 2
  | .bounds | .interval => 3

def Query.name : Query → String
  | .bound .lower => "lower"
  | .bound .upper => "upper"
  | .binary => "binary_search"
  | .find | .position => "find"
  | .bounds | .interval => "bounds"

def Query.packed (q : Query) := q matches .position | .interval
def Query.fields (q : Query) := if q.packed then 1 else q.width
def Query.all : List Query := [.bound .lower,.bound .upper,.binary,.find,.bounds,.position,.interval]

def Query.signature (q : Query) (proc : CheckedProc) (inputs : List Ty := [.span,.word]) :=
  let roles := proc.decl.args.map fun s => (if s.ty.intDomain? == some .word then .word else s.ty,s.live)
  let out := roles.drop inputs.length
  roles.take inputs.length == inputs.map (·,true) &&
    (if q.packed then out matches [(Ty.named ..,false)] else out == List.replicate q.fields (.word,false))

def hit (xs : Words) (key : UInt64) : Bool := lower xs key < upper xs key

def Query.exit (q : Query) (found : Bool) := if q = .binary then found else true

/-- The first word of a Surface sum is its zero-based declaration tag.
    Ok then Err for find; Missing then Found for bounds. -/
def Query.answer (q : Query) (lit : UInt64 → α) (found : Bool) (lo hi : α) : List α :=
  match q with
  | .bound .lower | .binary => [lo]
  | .bound .upper => [hi]
  | .find | .position => [lit (if found then 0 else 1), lo]
  | .bounds | .interval => [lit (if found then 1 else 0), lo, hi]

def Query.payload (q : Query) (xs : Words) (key : UInt64) :=
  q.answer id (hit xs key) (lower xs key).toUInt64 (upper xs key).toUInt64

def Query.result (q : Query) (xs : Words) (key : UInt64) : Slots :=
  let values := q.payload xs key
  if q.packed then #[some (.record (values.map .word))] else (values.map word).toArray

def Query.args (q : Query) (xs : Words) (key : UInt64) : Slots :=
  #[words xs,word key] ++ Array.replicate q.fields none

def Query.out (q : Query) (xs : Words) (key : UInt64) : Slots :=
  #[words xs,word key] ++ q.result xs key

structure Direct (p : Checked) (proc : CheckedProc) (q : Query) where
  signature : q.signature proc
  steps : Nat
  returns : ∀ (xs : Words), fits xs → Sorted xs → ∀ (key : UInt64) (policy : RunPolicy) (m : Memory),
    Returns p policy steps (frame proc (q.args xs key)) m (q.exit (hit xs key)) (q.out xs key) m

theorem Direct.executes (d : Direct p proc q) (xs : Words) (fit : fits xs) (sorted : Sorted xs)
    (key : UInt64) (enough : d.steps ≤ fuel) :
    Returns p policy fuel (frame proc (q.args xs key)) m (q.exit (hit xs key)) (q.out xs key) m :=
  (d.returns xs fit sorted key policy m).extend enough

theorem position_fits (fit : fits xs) (side : Side) (key : UInt64) :
    (side.position xs key).toUInt64.toNat = side.position xs key :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (side.position_le xs key) fit)

theorem hit_iff (sorted : Sorted xs) (key : UInt64) :
    hit xs key ↔ ∃ i : Nat, xs[i]? = some key := by simpa [hit] using found_iff sorted key

end Vive.Core.Reference.Library.Search
