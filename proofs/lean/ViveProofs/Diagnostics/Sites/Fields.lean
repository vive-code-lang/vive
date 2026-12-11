-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Planned
import Vive.Core.Check.PlaceOperands.Lower
import ViveProofs.Diagnostics.Sites.Projection

/-! During field placement each source instruction contributes a
    contiguous span. Its required field transfers precede or follow
    the instruction and inherit its location. -/
namespace ViveProofs.Diagnostics.Sites.Fields
open Vive.Core Check.PlaceOperands

def rows (b : Block) := view b.ops b.lines

def Aligned (b : Block) := b.ops.size = b.lines.size

def line (slots : Array Slot) (loc : String) (op : Op) : Line :=
  let words := match op with
    | .pack i fs => "pack" :: slots[i]!.name :: fs.map (slots[·]!.name)
    | .unpack i fs => "unpack" :: slots[i]!.name :: fs.map (slots[·]!.name)
    | _ => []
  {location := loc, content := .text words}

def transfer (slots : Array Slot) (site : String) (op : Op) : Row :=
  (.step op 0 0,line slots site op)

abbrev Adds (before after : Block) (items : List Row) := Added (before.ops,before.lines) (after.ops,after.lines) items

private theorem appended {b : Block} (h : Aligned b) (ins r) : Adds b (b.append ins r) [pair ins r] :=
  pushed (a := (b.ops,b.lines)) h ins r

theorem linear (h : Aligned b) (ops : List Op) (slots loc) :
    Adds b (b.linear ops slots loc) (ops.map (transfer slots loc)) := by
  induction ops generalizing b with
  | nil => exact .refl h
  | cons op ops ih =>
    let next := b.ops.size + 1
    have add := appended h (.step op next next) (line slots loc op)
    exact add.then_ (ih add.1)

theorem edge (h : Aligned b) (ops : List Op) (dest slots loc) :
    Adds b (b.edge ops dest slots loc).2 (ops.map (transfer slots loc)) := by
  unfold Block.edge
  cases ops
  · exact .refl h
  · exact linear h _ _ _

def after (ins : Instr) (edges : Bool → List Op) :=
  match ins with
  | .step op .. => if op.canTakeFailure then edges true ++ edges false else edges true
  | _ => []

def parts (slots : Array Slot) (ins : Instr) (row : Line) (pre post : List Op) :=
  pre.map (transfer slots row.location) ++ [pair ins row] ++ post.map (transfer slots row.location)

private theorem outgoing {base : Block} (h : Aligned base) (slots : Array Slot) (loc : String)
    (op : Op) (y n : Nat) (edges : Bool → List Op) :
    let a := base.edge (edges true) y slots loc
    let b := if op.canTakeFailure then a.2.edge (edges false) n slots loc else a
    Adds base b.2 ((after (.step op y n) edges).map (transfer slots loc)) := by
  have first := edge h (edges true) y slots loc
  dsimp only [after]
  split
  · rw [List.map_append]
    exact first.then_ (edge first.1 (edges false) n slots loc)
  · exact first

theorem span (h : Aligned b) (slots ins row ops arms) :
    Adds b (b.span slots ins row ops arms) (parts slots ins row ops (after ins arms)) := by
  have pre := linear h ops slots row.location
  have here := pre.then_ (appended pre.1 ins row)
  cases ins with
  | step op y n =>
    exact here.then_ (outgoing here.1 slots row.location op y n arms)
  | jump dst | ret dst | fault =>
    simp only [parts,after,List.map_nil,List.append_nil]
    exact here

def fragment (plan : Plan) (scope : ProcedureScope) (frame : Proc) (slots : Array Slot) (ins : Instr) (row : Line) :=
  rows (({} : Block).emit plan scope frame slots ins row)

private theorem fresh (slots ins row ops arms) :
    rows (({} : Block).span slots ins row ops arms) = parts slots ins row ops (after ins arms) :=
  (span (b := {}) rfl slots ins row ops arms).2

private theorem after_planned {ins : Instr} {edges : Bool → List Op}
    (h : ∀ flag, Batch plan (edges flag)) : Batch plan (after ins edges) := by
  unfold after
  split
  · split
    · exact List.forall_mem_append.mpr ⟨h true,h false⟩
    exact h true
  simp [Batch]

theorem partition (plan scope frame slots ins row) :
    ∃ pre post, fragment plan scope frame slots ins row = parts slots ins row pre post ∧ Batch plan pre ∧ Batch plan post := by
  unfold fragment Block.emit
  rw [fresh]
  refine ⟨_,_,rfl,?_,?_⟩
  · apply Batch.selected
  apply after_planned
  intro flag
  apply Batch.selected

theorem emit (h : Aligned b) (plan scope frame slots ins row) :
    Adds b (b.emit plan scope frame slots ins row) (fragment plan scope frame slots ins row) := by
  unfold fragment Block.emit
  rw [fresh]
  exact span h ..

end ViveProofs.Diagnostics.Sites.Fields
