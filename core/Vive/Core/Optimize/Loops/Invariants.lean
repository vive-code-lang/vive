-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Lap

namespace Vive.Core.Loops

/-- The success footprint bounds both edges. Build the union once, even
    when every access uses a different invariant. -/
private def writes? (p : CheckedProc) (stop : Nat) {goal : Nat → Prop} (pcs : List Nat) (found : Std.HashSet Nat)
    (close : ∀ i, i ∉ found → keeps p i stop pcs → goal i) :
    Option {changed : Std.HashSet Nat // ∀ i, i ∉ changed → goal i} :=
  match pcs with
  | [] => some ⟨found,fun i h => close i h rfl⟩
  | pc::tail =>
    match hit : p.code[pc]? with
    | some (.jump _) =>
      writes? p stop tail found fun i h rest =>
        close i h (by simp [keeps,hit,rest])
    | some (.step op ..) =>
      match known : Range.writtenSlots true op with
      | some slots =>
        writes? p stop tail (found.insertMany slots) fun i h rest => by
          simp only [Std.HashSet.mem_insertMany_list,List.contains_iff_mem,not_or] at h
          apply close i h.1
          have keep : Range.preservesSlot i op := by simp [Range.preservesSlot,known,h.2]
          obtain ⟨ds,writes,away⟩ := Range.preservesSlot_on_edge keep false
          simp [keeps,FixedGroups.untouched,hit,keep,writes,away,rest]
      | none => none
    | _ => none

/-- Window, field and row discovery share one index of stable, occupied
    arguments. A lap that uses none of them need not build the index. -/
abbrev Invariants (p : CheckedProc) (head : Nat) (body : List Nat) :=
  Thunk (Option ((k : Arg) → Option (PLift (keepsArg p head body k))))

def Invariants.ofLap (p : CheckedProc) (head : Nat) (body : List Nat) : Invariants p head body :=
  deferredIndex fun _ => do
    let writes ← writes? p head body {} fun _ _ h => h
    let occupied := p.occupiedAt head
    return fun (k : Arg) => show Option (PLift (keepsArg p head body k)) from
      match k with
      | .lit _ => some ⟨rfl⟩
      | .reg i => if h : i ∉ writes.val then
          if occupied i then some ⟨writes.property i h⟩ else none
        else none

/-- If the index cannot establish stability, check the edges of this lap. -/
def Invariants.keeps (index : Invariants p head body) (k : Arg) : Bool :=
  (index.get.bind (fun f => f k)).isSome || keepsArg p head body k

theorem Invariants.keeps_eq (index : Invariants p head body) (k : Arg) :
    index.keeps k = keepsArg p head body k := by
  unfold Invariants.keeps
  cases index.get.bind (fun f => f k) with
  | none => rfl
  | some h => simp [h.down]

/-- Every site indexed by the lap counter shares its phases and stride proof. -/
abbrev UnitCursor (s : Spine p) := {_c : Cursor p s.index s.head s.body // UnitTrip s}

def Spine.unitTrip? (s : Spine p)
    (stable : Invariants p s.head s.body := Invariants.ofLap p s.head s.body) : Option (UnitCursor s) := do
  if held : stable.keeps s.limit then
    let c ← Cursor.read? p s.index s.head s.body
    if stride : c.stride = 1 then return ⟨c,stable.keeps_eq _ ▸ held,stride ▸ c.full⟩
  none

end Vive.Core.Loops
