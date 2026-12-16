-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.IR.Program
import Vive.Core.Check.SlotNames
import Vive.Core.ValueInputs.Cleanup
import Vive.Core.Reference.FrameOccupancy.Layout

/-! Static tests for the origin of direct array owners. Both the linked
    and first-introduction certificates classify the same operations. -/
namespace Vive.Core.Reference.BankLifetime
open FrameOccupancy.Composition (layout)

def ClosedInputs (rs : List Record) (d : Proc) := ∀ a ∈ d.args, a.live → layout rs a.ty ≠ .owner ∧ layout rs a.ty ≠ .value
instance (rs d) : Decidable (ClosedInputs rs d) := by unfold ClosedInputs; infer_instance

def structural : Op → Bool
  | .pack .. | .inject .. | .compactOpen .. | .compactClose .. | .compactKeep .. | .compactLast ..
  | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin .. | .fillRange .. | .copyFromSlice .. | .appendSlice ..
  | .borrowCell .. | .restore .. | .init .. | .put .. | .releaseEmpty .. | .sinit .. | .sput .. | .smove .. => true
  | _ => false

/-- These primitive forms retain each surviving top-level owner in its
    slot. Operations that extract an owner from a product need additional
    origin evidence. -/
def sameSlot : Op → Bool
  | .scalar _ (.copy ..) | .scalar _ (.project ..) => false
  | .set .. | .countZeros .. | .bin .. | .divmod .. | .cmp .. | .boolEq .. | .select .. | .lookup ..
  | .load .. | .store .. | .openSpan .. | .clear .. | .endLoans .. | .scalar ..
  | .borrow .. | .len .. | .capacity .. | .equalViews .. | .openWindow .. | .lend ..
  | .byteLoad .. | .byteStore .. | .slen .. | .scap .. | .shas .. | .openSlice .. => true
  | _ => false

def ordinary (op : Op) := sameSlot op || structural op

/-- Values extracted from storage can become direct owners only at
    these destinations. A typed result rules that out for other layouts. -/
def destinations : Op → Option (List Nat)
  | .unpack _ fields | .caseOf _ _ fields _ => some fields
  | .object (.reborrow d _) | .scalar d _ | .take _ d | .stake _ _ d
  | .exchangeField _ _ _ d | .compactNext _ d | .compactNextBack _ d => some [d]
  | _ => none

def nonOwning (p : Checked) (q : CheckedProc) (i : Nat) :=
  let result := layout p.records (Check.slotAt q.decl i).ty
  result != .owner && result != .value

def onlyValues (p : Checked) (q : CheckedProc) (op : Op) :=
  (destinations op).any (List.all · (nonOwning p q))

def kept (d : Proc) (xs : List (Slot × Nat)) (i : Nat) : Prop :=
  i ∈ xs.map Prod.snd ∧ ValueInputs.retained d i

instance (d xs i) : Decidable (kept d xs i) := by unfold kept; infer_instance

/-- Every slot inspected as an owner at this cleanup is either restored
    from a retained bank or cleared. -/
def Cleans (d : Proc) (width : Nat) :=
  ∀ i : Fin width, kept d d.slots.zipIdx i.val ∨ i.val ∈ ValueInputs.cleanup d

-- Check each slot once, without rebuilding the kept and cleared lists.
instance (d width) : Decidable (Cleans d width) :=
  let slots := d.slots.toArray
  decidable_of_iff (∀ i : Fin width, slots[i.val]?.any fun s =>
    ValueInputs.bankType s.ty || ValueInputs.retained d i.val) (by
    unfold Cleans
    apply forall_congr'
    intro i
    simp only [slots, List.getElem?_toArray, kept, List.zipIdx_map_snd, ← List.range_eq_range',
      List.mem_range, ValueInputs.mem_cleanup]
    by_cases inside : i.val < d.slots.length
    · simp only [inside, true_and, getElem?_pos d.slots i.val inside, Option.any_some, ValueInputs.clears]
      cases ValueInputs.retained d i.val <;> simp
    · simp [inside, getElem?_neg d.slots i.val inside])

-- Keep the calculation of the slot count on the move and cleanup branches.
@[macro_inline] def bank (d : Proc) (width : Nat) : IR.Bank → Bool
  | .cleanup => decide (Cleans d width)
  | _ => true

/-- Local instructions whose direct array-owner provenance is determined
    from the operation and slot destinations. -/
@[macro_inline] def direct (d : Proc) (width : Nat) : Op → Bool
  | .alloc .. | .fromWords .. | .drop .. | .reserve .. | .protocol .. | .choice => true
  | .move i j => i < width && j < width
  | .bank op => bank d width op
  | act => ordinary act

/-- Both bank certificates require an in-frame position for every
    argument and a linked callee with exactly this arity. -/
def Fits (p : Checked) (q : CheckedProc) (name : String) (ids : List Nat) :=
  (∀ i ∈ ids, i < q.decl.slots.length) ∧
    (p.findProc? name).map (fun callee => callee.decl.args.length) = some ids.length

instance (p q name ids) : Decidable (Fits p q name ids) :=
  let width := q.decl.slotCount
  letI := Certification.decideAll (P := fun i => i < width) ids
  decidable_of_iff ((∀ i ∈ ids, i < width) ∧ (p.findProc? name).any (·.decl.args.length == ids.length)) (by
    unfold Fits
    cases p.findProc? name <;> simp [width, Proc.slots_length])

def Passable (width : Nat) (ids : List Nat) := ids.Nodup ∧ ∀ i ∈ ids, i < width
instance (width ids) : Decidable (Passable width ids) := by unfold Passable; infer_instance

end Vive.Core.Reference.BankLifetime
