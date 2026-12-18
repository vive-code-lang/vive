import Vive.Core.IR.Program

namespace Vive.Core.Range

def destinationWrites : DestinationOp Nat Arg → List Nat
  | .prepare d .. | .claim d .. | .cancel _ d => [d]
  | .fill _ d x | .finish d x => [d,x]

/-- Slots that can change on this edge. An unknown operation clears every
    observation. A call can replace each of its arguments on either return. -/
def writtenSlots (ok : Bool) : Op → Option (List Nat)
  | .destination op => some (destinationWrites op)
  | .object op => some op.slotWrites
  | .host h => some h.destination.toList
  | .equalViews d .. | .set d _ | .countZeros _ d _ | .bin _ d .. | .select _ d .. | .len d _ | .capacity d _ | .scap d _ | .slen d _ | .compactLast d _ | .sfind d .. | .smask d .. | .clear d | .drop d => some [d]
  | .openScalar d .. | .scalar d _ | .borrowCell d .. | .load d .. | .store d .. | .copyWithin d .. | .extendWithin d .. | .reverseRange d .. | .fillRange d .. | .copyFromSlice d .. | .appendSlice d .. | .smoveWithin d .. | .srotate d .. | .lookup d _ | .byteLoad d .. | .octetLoad d .. => some (if ok then [d] else [])
  | .alloc d _ | .fromWords d _ | .reserve d _ | .shrinkTo d _ | .swap d ..
  | .openSpan d .. | .octetFind d .. => some [d]
  | op => match op with
    | .move src dst | .exchange src _ dst | .compactOpen dst src _ => some [src,dst]
    | .put src dst | .take src dst | .sput src _ dst | .stake src _ dst | .smove src _ dst _
    | .cellStorage dst src _ | .exchangeField src _ _ dst => some (if ok then [src,dst] else [])
    | .lend d .. | .restore d .. => some [d]
    | .endLoans fields => some fields
    | .openWindow ⟨d,_,_,_,_⟩ => some (if ok then [d] else [])
    | .caseOf src _ fields borrowed => some (if ok then (if borrowed then fields else src :: fields) else [])
    | .pack dst fields | .unpack dst fields | .inject dst _ fields => some (dst :: fields)
    | .divmod q r .. => some (if ok then [q,r] else [])
    | .cmp .. | .boolEq .. | .byteStore .. | .shas .. => some []
    | .call _ _ args _ => some args
    | _ => none

/-- A known success footprint excludes a slot on both ordinary returns. -/
abbrev preservesSlot (i : Nat) (op : Op) :=
  (writtenSlots true op).any fun changed => !changed.contains i

@[simp] theorem preservesSlot_call (i name types args windows) :
    preservesSlot i (.call name types args windows) = !args.contains i := rfl

/-- On refusal a known footprint is either empty or the same as on success. -/
theorem writes_on_edge (op : Op) (ok : Bool) :
    writtenSlots ok op = some [] ∨ writtenSlots ok op = writtenSlots true op := by
  cases ok
  · cases op <;> first | exact .inl rfl | exact .inr rfl
  · exact .inr rfl

theorem preservesSlot_on_edge {op : Op} {i : Nat} (kept : preservesSlot i op = true) (ok : Bool) :
    ∃ changed, writtenSlots ok op = some changed ∧ i ∉ changed := by
  rcases writes_on_edge op ok with empty | same
  · exact ⟨[],empty,by simp⟩
  · rw [same]
    cases h : writtenSlots true op with
    | none => simp [preservesSlot,h] at kept
    | some xs => exact ⟨xs,rfl,by simpa [preservesSlot,h,List.contains_iff_mem] using kept⟩

-- Generate the equations once here for clients that simplify a known operation.
attribute [local simp] writtenSlots

end Vive.Core.Range
