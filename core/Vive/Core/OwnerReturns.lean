import Vive.Core.Reference.SlotTransfer
import Vive.Core.ReferenceHistory
import Vive.Core.OwnerHeaders

namespace Vive.Core
open Reference

namespace OwnerHeaders

private theorem header_slot (s : Slots) (i : Nat) : header s i = tag s[i]?.join := by
  unfold header liveAt
  cases s[i]?.join <;> rfl

private theorem header_get (s : Slots) (i : Nat) : header s i = tag s[i]! := by
  rw [CallInventory.value_eq_join,header_slot]

private theorem assigned {s : Slots} {d : Nat} {value : Option Value} (present : header (s.set! d value) d = some h) :
    tag value = some h := by
  rw [header_get,CallInventory.value_eq_join] at present
  by_cases inside : d < s.size
  · simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside] using present
  · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside,tag] at present

theorem allocation_size {s : Slots} {id : Nat} {cells : Array UInt64}
    (present : header (s.set! d (some (.owner id cells))) d = some h) : h.2 = cells.size := by
  have same : (some id,cells.size) = h := Option.some.inj (assigned present)
  exact (congrArg Prod.snd same).symm

theorem moved_header {s : Slots} (raw : runOp policy s m (.move src dst) = .ok out)
    (present : header out.slots dst = some h) : header s src = some h := by
  cases read : liveAt s src with
  | error => simp [runOp,read,bind,Except.bind] at raw
  | ok value =>
    simp [runOp,read,bind,Except.bind,pure,Except.pure] at raw
    subst out
    have moved := assigned present
    simp only [header,tag,read,Except.toOption]
    cases value <;> exact moved

theorem entry_slot {i j : Nat} {s : Slots} {callee : CheckedProc} {args : List Nat} (pair : (i,j) ∈ args.zipIdx) :
    ((entrySlots callee (args.map (fun i => s[i]!)).toArray)[j]?).join = s[i]?.join := by
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  have inside := (List.getElem?_eq_some_iff.mp atArg).1
  unfold entrySlots
  rw [Array.getElem?_append_left (by simpa using inside),List.getElem?_toArray,List.getElem?_map]
  simp [atArg,CallInventory.value_eq_join]

theorem entry_word {args : List Nat} (pair : (i,j) ∈ args.zipIdx) (seen : readArg s (.reg i) = .ok n) :
    Range.word (entrySlots callee (args.map (fun i => s[i]!)).toArray) j = n.toNat := by
  simp only [Range.word,readArg,liveAt,entry_slot (s := s) (callee := callee) pair]
  cases h : s[i]?.join with
  | none =>
    have absent : liveAt s i = .error s!"reference: vacant slot {i}" := by rw [liveAt,h]; rfl
    simp [readArg,absent,bind,Except.bind] at seen
  | some v =>
    cases v <;> simp_all [readArg,liveAt,bind,Except.bind,pure,Except.pure,Except.toOption]

private theorem entry_header {args : List Nat} (pair : (i,j) ∈ args.zipIdx) :
    header (entrySlots callee (args.map (fun i => s[i]!)).toArray) j = header s i := by
  rw [header_get,header_get,CallInventory.value_eq_join (entrySlots callee _) j,entry_slot pair]
  exact congrArg tag (CallInventory.value_eq_join s i).symm

theorem entry_extent {args : List Nat} (pair : (i,j) ∈ args.zipIdx) :
    Range.extent (entrySlots callee (args.map (fun i => s[i]!)).toArray) j = Range.extent s i := by
  rw [header_extent,header_extent,entry_header pair]

/-- A passed slot gets the last matching formal, even if actuals repeat. -/
private theorem received (passed : i ∈ args)
    (walk : Analysis.Visit (RawStep q policy) (entrySlots q (SlotTransfer.actuals s args)) pc returned) :
    (header (SlotTransfer.restored s args returned) i = none ∧ header s i = none) ∨
    ∃ j, (i,j) ∈ args.zipIdx ∧ header (SlotTransfer.restored s args returned) i = header returned j := by
  by_cases inside : i < s.size
  · obtain ⟨j,atArg,same⟩ := SlotTransfer.received (out := returned) passed inside
    have room : j < returned.size := by
      rw [RawStep.size walk,entrySlots,Array.size_append,SlotTransfer.actuals_size]
      exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atArg).1 (Nat.le_add_right ..)
    exact .inr ⟨j,List.mem_zipIdx_iff_getElem?.mpr atArg,by rw [header_slot,header_slot,same room]⟩
  · have miss : (SlotTransfer.restored s args returned).size ≤ i := by
      simpa [SlotTransfer.restored,restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt inside
    left
    simp [header_slot,Array.getElem?_eq_none miss,Array.getElem?_eq_none (Nat.le_of_not_gt inside),tag]

/-- The ordered return writes preserve a tracked header even when an actual
    appears multiple times. Each matching formal must preserve it. -/
theorem on_raw_return {args : List Nat} {s returned : Slots}
    (body : Analysis.Visit (RawStep callee policy) (entrySlots callee (args.map (fun n => s[n]!)).toArray) pc returned)
    (allFixed : ∀ j, (i,j) ∈ args.zipIdx → fixed callee j = true) :
    header (restoreArgs (moveArgs s args) args returned) i = header s i := by
  by_cases passed : i ∈ args
  · rcases received passed body with ⟨empty, prior⟩ | ⟨j, where_, same⟩
    · exact empty.trans prior.symm
    · exact same.trans ((reference_header (allFixed j where_) body).trans (entry_header where_))
  · exact header_congr (Range.call_other _ _ _ _ passed)

/-- A move cannot create a fresh header, even at an intermediate PC. -/
private theorem moving_origin (only : onlyMoves q) (walk : Analysis.Visit (RawStep q policy) start pc r)
    (seen : header r i = some h) : ∃ k, header start k = some h := by
  have moveAt {pc yes no : Nat} {op : Op} (site : q.code[pc]? = some (.step op yes no)) : ∃ a b, op = .move a b := by
    obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
    have move := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp only).2 pc bound
    rw [eq] at move
    dsimp only at move
    split at move
    · exact ⟨_,_,rfl⟩
    · contradiction
  induction walk generalizing i with
  | entry => exact ⟨i,seen⟩
  | next _ edge prior =>
    cases edge with
    | jump | windowRefused | denied => exact prior seen
    | scheduled site event =>
      obtain ⟨_,_,rfl⟩ := moveAt site
      cases event
    | call site _ _ => obtain ⟨_,_,impossible⟩ := moveAt site; cases impossible
    | op site raw =>
      obtain ⟨a,b,rfl⟩ := moveAt site
      by_cases dst : i = b
      · exact prior (OwnerHeaders.moved_header raw (dst ▸ seen))
      by_cases src : i = a
      · obtain ⟨v,read,done⟩ := Result.bind_ok raw
        cases done
        simp [header_slot,Array.set!_eq_setIfInBounds,Ne.symm dst,←src,Array.getElem?_setIfInBounds_self] at seen
        split at seen <;> contradiction
      have same := Range.reference_writes raw (changed := [a,b]) rfl i (by simp [src,dst])
      exact prior ((OwnerHeaders.header_congr same).symm.trans seen)

/-- A returned header originated at some argument of the checked local worker. -/
theorem moved_origin (only : onlyMoves q) (passed : i ∈ args)
    (walk : Analysis.Visit (RawStep q policy) (entrySlots q (SlotTransfer.actuals s args)) pc returned)
    (seen : header (SlotTransfer.restored s args returned) i = some h) :
    ∃ src ∈ args, header s src = some h := by
  obtain ⟨j,_,same⟩ := (received passed walk).resolve_left (by simp [seen])
  rw [same] at seen
  obtain ⟨k,old⟩ := moving_origin only walk seen
  cases arg : args[k]? with
  | some src =>
    refine ⟨src,List.mem_of_getElem? arg,?_⟩
    exact (entry_header (List.mem_zipIdx_iff_getElem?.mpr arg)).symm.trans old
  | none =>
    have vacant := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp only).1).2
    rw [entry_vacant_locals ⟨rfl,vacant⟩,header_slot,Array.getElem?_append_right] at old
    · simp only [Array.getElem?_replicate] at old
      split at old <;> contradiction
    · simpa using List.getElem?_eq_none_iff.mp arg

theorem on_return {args : List Nat} {s returned : Slots}
    (body : History p policy callee (entrySlots callee (args.map (fun n => s[n]!)).toArray) pc returned)
    (allFixed : ∀ j, (i,j) ∈ args.zipIdx → fixed callee j = true) :
    header (restoreArgs (moveArgs s args) args returned) i = header s i :=
  on_raw_return body.toRaw allFixed

end OwnerHeaders
end Vive.Core
