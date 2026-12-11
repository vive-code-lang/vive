-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Lap

namespace Vive.Core.Loops

/-- The success footprint bounds both edges. Build the union once, even
    when every access uses a different invariant. -/
private def writes? (p : CheckedProc) (stop : Nat) :
    (pcs : List Nat) → Option {changed : Std.HashSet Nat // ∀ i, i ∉ changed → keeps p i stop pcs}
  | [] => some ⟨{},by simp [keeps]⟩
  | pc::tail => do
    let rest ← writes? p stop tail
    match hit : p.code[pc]? with
    | some (.jump _) =>
      return ⟨rest.val,by
        intro i h
        simp [keeps_cons,FixedGroups.untouched,hit,rest.property i h]⟩
    | some (.step op ..) =>
      match known : Range.writtenSlots true op with
      | some slots =>
        return ⟨rest.val.insertMany slots,by
          intro i h
          simp only [Std.HashSet.mem_insertMany_list,List.contains_iff_mem,not_or] at h
          have keep : Range.preservesSlot i op := by simp [Range.preservesSlot,known,h.2]
          simp only [keeps_cons,Bool.and_eq_true,rest.property i h.1,and_true,List.all_eq_true]
          intro edge _
          obtain ⟨ds,writes,away⟩ := Range.preservesSlot_on_edge keep edge.2
          simp [FixedGroups.untouched,hit,writes,away]⟩
      | none => none
    | _ => none

/-- Window, field and row discovery share one index of stable, occupied
    arguments. A lap that uses none of them need not build the index. -/
abbrev Invariants (p : CheckedProc) (head : Nat) (body : List Nat) :=
  Thunk (Option ((k : Arg) → Option (PLift (keepsArg p head body k))))

def Invariants.ofLap (p : CheckedProc) (head : Nat) (body : List Nat) : Invariants p head body :=
  deferredIndex fun _ => do
    let writes ← writes? p head body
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

end Vive.Core.Loops
