-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Optimization.StorageFlow
import Vive.Analysis.ForwardLoads.Flow

/-! Validate forwarding the result of a completed word access. The
observation includes the concrete cell and a second place to read its
contents. Changes to the owner, index or saved word invalidate it. -/

namespace Vive.Compiler.Optimization.Cells
open Core Reference Correspondence.Frame
open Analysis.ForwardLoads (Cell)
open Core.IR.Arg (onRegister)

def Snapshot (c : Cell) (s : Slots) :=
  ∃ cells i v, readWords s c.owner = .ok cells ∧ readArg s c.index = .ok i ∧
    cells[i.toNat]? = some v ∧ readArg s c.value = .ok v

abbrev Facts := Analysis.ForwardLoads.Facts
abbrev Holds := Flow.Holds Snapshot

private theorem arg_same (test : onRegister f a) (preserved : ∀ i, f i = true → t[i]? = s[i]?) :
    readArg t a = readArg s a := by
  cases a <;> try rfl
  simp only [readArg,liveAt,preserved _ test]

private theorem words_same (eq : t[i]? = s[i]?) : readWords t i = readWords s i := by
  simp only [readWords,liveAt,eq]

private theorem view (xs : Array UInt64) (i : Nat) (hit : xs[i]? = some v) : xs.toSubarray[i]? = some v := by
  obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  have bound : i < xs.toSubarray.size := by simpa [Array.toSubarray,Subarray.size] using valid
  rw [getElem?_pos xs.toSubarray i bound]
  change some (xs.toSubarray.get ⟨_,bound⟩) = _
  simp [Subarray.get,Array.toSubarray]

private theorem arg_write (preserved : onRegister (d != ·) a) : readArg (s.set! d v) a = readArg s a :=
  arg_same preserved (fun i h => Range.set_other d v i (by simpa [ne_comm] using h))

private theorem loaded (raw : runOp policy s m (.load d src k) = .ok out)
    (ok : out.ok) (bound : d < s.size) (other : d ≠ src) (safe : onRegister (d != ·) k) :
    Snapshot ⟨src,k,.reg d⟩ out.slots := by
  obtain ⟨cells,read,h⟩ := Result.bind_ok raw
  obtain ⟨i,index,last⟩ := Result.bind_ok h
  dsimp only at last
  cases needle : cells[i.toNat]? <;> simp only [needle] at last <;> cases last
  · cases ok
  · rename_i v
    refine ⟨cells,i,v,(words_same (Range.set_other d _ src (by simpa using other.symm))).trans read,(arg_write safe).trans index,needle,?_⟩
    simp only [readArg,liveAt_set_self bound,bind,Except.bind,pure,Except.pure]

private theorem stored (raw : runOp policy s m (.store src k val) = .ok out)
    (ok : out.ok) (bound : src < s.size) (index : onRegister (src != ·) k) (saved : onRegister (src != ·) val) :
    Snapshot ⟨src,k,val⟩ out.slots := by
  obtain ⟨v,at_,hit⟩ := Result.bind_ok raw
  cases v <;> try contradiction
  rename_i id cells
  obtain ⟨i,read,next⟩ := Result.bind_ok hit
  obtain ⟨w,word,done⟩ := Result.bind_ok next
  dsimp only at done
  split at done <;> cases done
  · cases ok
  · rename_i room
    refine ⟨(cells.set! i.toNat w).toSubarray,i,w,?_,(arg_write index).trans read,?_,(arg_write saved).trans word⟩
    · simp only [readWords,liveAt_set_self bound,pure,Except.pure,bind,Except.bind]
    · apply view
      rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt (by omega)]

private def capture (size : Nat) (op : Op) (ok : Bool) : Option Cell :=
  match op with
  | .load d src i => if ok ∧ d < size ∧ d ≠ src ∧ onRegister (d != ·) i then some ⟨src,i,.reg d⟩ else none
  | .store src i v => if ok ∧ src < size ∧ onRegister (src != ·) i ∧ onRegister (src != ·) v then some ⟨src,i,v⟩ else none
  | _ => none

private theorem capture_valid (raw : runOp policy s m op = .ok out)
    (hit : capture s.size op out.ok = some c) : Snapshot c out.slots := by
  unfold capture at hit
  split at hit <;> try contradiction
  all_goals
    split at hit <;> try contradiction
    rename_i known
    obtain ⟨ok,range,a,b⟩ := known
    cases hit
  · exact loaded raw ok range a b
  · exact stored raw ok range a b

/-- Keep the original cell and the one with known operands resolved.
Overwriting the carrier can invalidate only the first snapshot. -/
private def access (size : Nat) (aliases : Homes.Facts) (op : Op) (ok : Bool) : Facts :=
  let first := capture size op ok
  let resolved := capture size (Homes.mapReads (Homes.original aliases) op) ok
  if resolved == first then first.toList else first.toList ++ resolved.toList

private theorem accessed (raw : runOp policy s m op = .ok out) (prior : Homes.Holds aliases s)
    (hit : c ∈ access s.size aliases op out.ok) : Snapshot c out.slots := by
  unfold access at hit
  dsimp only at hit
  split at hit
  · exact capture_valid raw (Option.mem_toList.mp hit)
  rcases List.mem_append.mp hit with a|b
  · exact capture_valid raw (Option.mem_toList.mp a)
  apply capture_valid (hit := Option.mem_toList.mp b)
  rw [Homes.run_mapReads (fun a => (Homes.original_reads prior a).1)
    (fun a => (Homes.original_reads prior a).2),raw]

def keep (live : Nat → Bool) (facts : Facts) := facts.filter (Cell.retained live)

theorem kept (known : Holds facts s) (same : ∀ i, live i = true → t[i]? = s[i]?) :
    Holds (keep live facts) t := by
  intro c hit
  obtain ⟨member,ok⟩ := List.mem_filter.mp hit
  simp only [Cell.retained,Bool.and_eq_true] at ok
  simpa only [Snapshot,words_same (same _ ok.1.1),arg_same ok.1.2 same,arg_same ok.2 same] using known c member

def observe (size : Nat) (aliases : Homes.Facts) (saved : Facts) (op : Op) (ok : Bool) : Facts :=
  match op with
  | .load .. | .store .. => if ok then access size aliases op ok ++ saved else saved
  | _ => saved

theorem observed (raw : runOp policy s m op = .ok out) (prior : Homes.Holds aliases s)
    (saved : Holds facts out.slots) : Holds (observe s.size aliases facts op out.ok) out.slots := by
  unfold observe
  split <;> try exact saved
  all_goals
    split <;> try exact saved
    intro c hit
    rcases List.mem_append.mp hit with took | retained
    · exact accessed raw prior took
    · exact saved c retained

def select (facts : Facts) (aliases : Homes.Facts) (owner : Nat) (index : Arg) :=
  (facts.find? fun c => c.owner == owner && Homes.sameWord aliases c.index index).map Cell.value

theorem forwarded (known : Holds facts s) (words : Homes.Holds aliases s) (hit : select facts aliases owner index = some value) :
    runOp policy s mem (.set dst value) = runOp policy s mem (.load dst owner index) := by
  obtain ⟨cell,found,rfl⟩ := Option.map_eq_some.mp hit
  have test := List.find?_some found
  obtain ⟨fromOwner,fromIndex⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨cells,i,v,read,num,cellVal,val⟩ := known _ (List.mem_of_find?_eq_some found)
  rw [eq_of_beq fromOwner] at read
  rw [Homes.same_read fromIndex words] at num
  simp only [runOp,val,read,num,cellVal,bind,Except.bind,pure,Except.pure]

def rewrite (cells : Thunk Facts) (aliases : Thunk Homes.Facts) (op : Op) : Op :=
  match op with
  | .load d src i => match select cells.get aliases.get src i with
    | none => op
    | some x => .set d x
  | _ => op

theorem matchesAccess (known : Holds cells.get s) (words : Homes.Holds aliases.get s) :
    runOp policy s m (rewrite cells aliases op) = runOp policy s m op := by
  unfold rewrite
  split <;> try rfl
  split <;> try rfl
  exact forwarded known words (by assumption)

end Vive.Compiler.Optimization.Cells
