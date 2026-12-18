import Vive.Core.IR.Program

namespace Vive.Core.Range

set_option compiler.extract_closed false

local macro_rules
| `(destinationSlots ($op:term)) => Operand.writes DestinationOp.fieldRoles op
| `(knownWrites $op:ident $ok:ident (both := [$always:ident,*]) (success := [$success:ident,*])) => do
  let always := always.getElems.map Lean.TSyntax.getId
  let success := success.getElems.map Lean.TSyntax.getId
  Operand.onFields Operation.fieldRoles op fun ctor fields => do
    -- These two transfers record the consumed source before its destination.
    let fields := if [`compactOpen,`cellStorage].contains ctor then fields.reverse else fields
    let slots ← Operand.slotList true fields
    if always.contains ctor then `(some $slots)
    else if success.contains ctor then `(some (if $ok then $slots else [])) else `(none)

set_option compiler.extract_closed true

def destinationWrites (op : DestinationOp Nat Arg) : List Nat := destinationSlots (op)

/-- Slots that can change on this edge. An unknown operation clears every
    observation. A call can replace each of its arguments on either return. -/
def writtenSlots (ok : Bool) (op : Op) : Option (List Nat) :=
  match op with
  | .destination op => some (destinationWrites op)
  | .object op => some op.slotWrites
  | .host h => some h.destination.toList
  | .restore d .. => some [d]
  | .openWindow ⟨d,_,_,_,_⟩ => some (if ok then [d] else [])
  | .caseOf src _ fields borrowed => some (if ok then (if borrowed then fields else src :: fields) else [])
  | .byteStore .. => some []
  | .call _ _ args _ => some args
  | op => knownWrites op ok
      (both := [equalViews,set,countZeros,bin,select,len,capacity,scap,slen,compactLast,sfind,smask,clear,drop,alloc,
        fromWords,reserve,shrinkTo,swap,openSpan,octetFind,move,exchange,compactOpen,lend,endLoans,pack,unpack,inject,
        cmp,boolEq,shas])
      (success := [openScalar,scalar,borrowCell,load,store,copyWithin,extendWithin,reverseRange,fillRange,copyFromSlice,appendSlice,
        smoveWithin,srotate,lookup,byteLoad,octetLoad,put,take,sput,stake,smove,cellStorage,exchangeField,divmod])

/-- A known success footprint excludes a slot on both ordinary returns. -/
@[noinline] abbrev preservesSlot (i : Nat) (op : Op) :=
  -- Specialize the membership test for the many singleton footprints.
  (inline (writtenSlots true op)).any fun xs => !(inline (xs.contains i))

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
