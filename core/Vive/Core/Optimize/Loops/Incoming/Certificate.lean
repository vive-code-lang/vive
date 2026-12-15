-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.Difference.Certificate
import Vive.Core.Optimize.CallIndex
import Vive.Core.Optimize.Entries

/-! A helper may rely on a minimum view extent if every call passes a
    large enough window or inherits that extent from its own caller. -/
namespace Vive.Core.Loops

abbrev Extents := List (Nat × Nat)
abbrev ExtentIndex := Std.HashMap String Extents

namespace Incoming

def meet (a b : Extents) : Extents :=
  a.filterMap fun (i,n) => (b.lookup i).map fun m => (i,min n m)

def extend (known : Extents) (i bytes : Nat) : Extents :=
  if bytes ≤ (known.lookup i).getD 0 then known
  else (i,bytes) :: known.filter (fun entry => entry.1 != i)

def field (kept : List Nat) : Op → Option (Nat × Nat)
  | .byteLoad _ i (.lit at_) fmt | .byteStore i (.lit at_) _ fmt =>
    if kept.contains i then some (i,at_.toNat + fmt.bytes) else none
  | _ => none

def next (p : CheckedProc) (kept : List Nat) (pc : Nat) (before : Extents) : List (Nat × Extents) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,before)]
  | some (.step op yes no) =>
    [(yes,(field kept op).elim before fun (i,n) => extend before i n),(no,before)]
  | _ => []

/-- A checked field establishes a prefix only on success. A join
    retains only the smaller prefix common to every incoming path. -/
def observed (p : CheckedProc) (kept : List Nat) : Array (Option Extents) :=
  if p.code.any (fun | .step op .. => (field kept op).isSome | _ => false)
  then (Analysis.forward p.code.size [] meet (next p kept)).getD #[] else #[]

def large (bounds : Thunk (GapPlan.Plan p)) (pc size : Nat) : Arg → Bool
  | .lit n => size ≤ n.toNat
  | .reg i => bounds.get.proveGap pc (.word i) .zero size

inductive Basis where
  | proved | forwarded (callerSlot : Nat) | missing

/-- The prepared descriptor belongs to the last window for this position.
    Requiring every matching window to fit also covers repeated positions. -/
def basis (minima : Thunk (Array (Option Extents))) (bounds : Thunk (GapPlan.Plan p))
    (pc : Nat) (args : List Nat) (ws : List CallWindow) (i size : Nat) : Basis :=
  match args[i]? with
  | none => .missing
  | some view =>
    if ws.any (·.position == i) then
      if ws.all (fun w => w.position != i || large bounds pc size w.count) then .proved else .missing
    else if ((minima.get[pc]?.join.getD []).lookup view).any (size ≤ ·) then .proved
    else .forwarded view

def Basis.holds (row : Extents) (size : Nat) : Basis → Bool
  | .proved => true
  | .forwarded view => (row.lookup view).any (size ≤ ·)
  | .missing => false

/-- Window counts may use any certified lower bounds for this procedure. -/
abbrev Floors := (p : CheckedProc) → GapPlan.Plan p

def caller (inputs : InputPlan) (rows : ExtentIndex) (floors : Floors) (p : CheckedProc) : Bool :=
  let current := rows.getD p.decl.name []
  let kept := inputs.getD p.decl.name []
  let minima := Thunk.mk fun _ => observed p kept
  let bounds := Thunk.mk fun _ => floors p
  current.all (fun (i,_) => kept.contains i) &&
    Analysis.Indexed.allArray p.code fun pc ins =>
      match ins with
      | .step (.call callee _ args windows) .. =>
        (rows.getD callee []).all fun (i,n) => (basis minima bounds pc args windows i n).holds current n
      | _ => true

def closed (graph : Checked) (root : String) (inputs : InputPlan) (rows : ExtentIndex) (floors : Floors) :=
  (graph.openEntries root).all (fun n => (rows.getD n []).isEmpty) && graph.procs.all (caller inputs rows floors)

theorem closed_empty (graph : Checked) (root : String) (inputs : InputPlan) (bounds : Floors) :
    closed graph root inputs {} bounds := by
  simp [closed,caller,Analysis.Indexed.allArray]
  intro p _ op pc _
  split <;> rfl

end Incoming
end Vive.Core.Loops
