import Vive.Values.ReferenceHistory
import Vive.Values.OwnerHeaders

namespace Vive.Values
open Reference

theorem Reference.History.toRaw (path : History p policy proc start pc s) :
    Optimize.Visit (Range.RawStep proc policy) start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior (.jump atPC)
  | op _ atPC raw prior => exact .next prior (.op atPC raw)
  | windowRefused _ atPC _ prior => exact .next prior (.windowRefused atPC)
  | call _ atPC _ _ _ _ prior _ => exact .next prior (.call atPC _ _)

namespace OwnerHeaders

private def tag : Option Value → Option (Option Nat × Nat)
  | some (.owner id cells) => some (some id,cells.size)
  | some (.span cells) => some (none,cells.size)
  | some (.reference (.owner _ cells)) => some (none,cells.size)
  | _ => none

private theorem get_slot (s : Slots) (i : Nat) : s[i]! = s[i]?.join := by
  by_cases h : i < s.size
  · simp [getElem!_pos s i h,Array.getElem?_eq_getElem h]
  · simp [getElem!_neg s i h,Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem header_get (s : Slots) (i : Nat) : header s i = tag s[i]! := by
  rw [get_slot]
  unfold header liveAt
  cases s[i]?.join with
  | none => rfl
  | some v => cases v <;> rfl

private theorem assigned {s : Slots} {d : Nat} {value : Option Value} (present : header (s.set! d value) d = some h) :
    tag value = some h := by
  rw [header_get,get_slot] at present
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
    simp only [header,read,Except.toOption]
    cases value <;> exact moved

theorem entry_slot {i j : Nat} {s : Slots} {callee : CheckedProc} {args : List Nat} (pair : (i,j) ∈ args.zipIdx) :
    ((entrySlots callee (args.map (fun i => s[i]!)).toArray)[j]?).join = s[i]?.join := by
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  have inside := (List.getElem?_eq_some_iff.mp atArg).1
  unfold entrySlots
  rw [Array.getElem?_append_left (by simpa using inside),List.getElem?_toArray,List.getElem?_map]
  simp [atArg,get_slot]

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
  rw [header_get,header_get,get_slot (entrySlots callee _) j,entry_slot pair]
  exact congrArg tag (get_slot s i).symm

theorem entry_extent {args : List Nat} (pair : (i,j) ∈ args.zipIdx) :
    Range.extent (entrySlots callee (args.map (fun i => s[i]!)).toArray) j = Range.extent s i := by
  rw [header_extent,header_extent,entry_header pair]

private theorem moved_size (s : Slots) (args : List Nat) : (moveArgs s args).size = s.size := by
  induction args generalizing s with
  | nil => rfl
  | cons a rest ih => simpa [moveArgs,Array.set!_eq_setIfInBounds] using ih (s.set! a none)

private theorem folded_header {i : Nat} {result : Option (Option Nat × Nat)} (returned : Slots)
    (pairs : List (Nat × Nat)) (s : Slots) (inside : i < s.size)
    (starts : header s i = result ∨ ∃ j, (i,j) ∈ pairs)
    (same : ∀ j, (i,j) ∈ pairs → tag returned[j]! = result) :
    header (pairs.foldl (fun (s : Slots) (a,k) => s.set! a returned[k]!) s) i = result := by
  induction pairs generalizing s with
  | nil => simpa using starts
  | cons p rest ih =>
    obtain ⟨a,k⟩ := p
    let next := s.set! a returned[k]!
    have fit : i < next.size := by simpa [next,Array.set!_eq_setIfInBounds] using inside
    apply ih next fit _ (fun j h => same j (List.mem_cons_of_mem _ h))
    by_cases hit : i = a
    · subst a
      left
      rw [header_get,get_slot]
      simpa [next,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside]
        using same k (by simp)
    · rcases starts with initial | ⟨j,member⟩
      · left
        rw [header_get,get_slot] at initial ⊢
        simpa [next,Array.set!_eq_setIfInBounds,Ne.symm hit] using initial
      · right
        exact ⟨j,(List.mem_cons.mp member).resolve_left (by simp [hit])⟩

/-- The ordered return writes preserve a tracked header even when an actual
    appears multiple times. Each matching formal must preserve it. -/
theorem on_return {args : List Nat} {s returned : Slots}
    (body : History p policy callee (entrySlots callee (args.map (fun n => s[n]!)).toArray) pc returned)
    (allFixed : ∀ j, (i,j) ∈ args.zipIdx → fixed callee j = true) :
    header (restoreArgs (moveArgs s args) args returned) i = header s i := by
  by_cases passed : i ∈ args
  · by_cases fit : i < s.size
    · apply folded_header returned args.zipIdx _ (by simpa [moved_size] using fit)
      · right
        obtain ⟨j,atArg⟩ := List.mem_iff_getElem?.mp passed
        exact ⟨j,List.mem_zipIdx_iff_getElem?.mpr atArg⟩
      · intro j member
        rw [← header_get,reference_header (allFixed j member) body.toRaw,entry_header member]
    · have size : (restoreArgs (moveArgs s args) args returned).size = s.size := by
        suffices h : ∀ (s : Slots) (ps : List (Nat × Nat)), (ps.foldl (fun (s : Slots) (a,k) =>
            s.set! a returned[k]!) s).size = s.size by rw [restoreArgs,h,moved_size]
        intro s ps
        induction ps generalizing s with
        | nil => rfl
        | cons p rest ih => simpa [Array.set!_eq_setIfInBounds] using ih (s.set! p.1 returned[p.2]!)
      simp [header,liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt fit),
        Array.getElem?_eq_none (by omega : (restoreArgs (moveArgs s args) args returned).size ≤ i)]
  · rw [header_get,header_get,get_slot,get_slot,Range.call_other s returned args i passed]

end OwnerHeaders
end Vive.Values
