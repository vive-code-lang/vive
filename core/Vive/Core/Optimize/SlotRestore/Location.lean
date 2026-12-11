-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrameProof
import Vive.Core.Optimize.SlotRestore.Holder
import Vive.Core.Result.Lists

/-! Follow a logical store location through packing, unpacking and calls.
Both vacancy and element-presence proofs use this relation. -/
namespace Vive.Core.SlotRestore
open Reference
variable {s : Slots} {i j k : Nat} {fs : List Nat} {vs : List Value} {h g : Holder}

private def descend : List Nat → Value → Option Value
  | [], v => some v
  | i::path,.record xs => xs[i]?.bind (descend path)
  | _,_ => none

/-- Any read of this logical place must recover the same indexed store. -/
def Located (h : Holder) (s : Slots) (v : Value) :=
  ∀ x, liveAt s h.slot = .ok x → descend h.fields x = some v

theorem read_written (h : liveAt (s.set! i (some v)) i = .ok x) : x = v := by
  by_cases inside : i < s.size
  · simpa [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside] using h.symm
  · simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside] at h

private def scatter (s : Slots) (fs : List Nat) (vs : List Value) :=
  (fs.zip vs).foldl (fun frame (i,v) => frame.set! i (some v)) s

private theorem scatter_away (away : k ∉ fs) : (scatter s fs vs)[k]? = s[k]? := by
  exact Range.assigned_other s (fs.zip vs) some
    fun _ pair same => away (same ▸ (List.of_mem_zip pair).1)

private theorem scatter_read (field : fs[j]? = some k) (val : vs[j]? = some v)
    (last : k ∉ fs.drop (j+1)) (read : liveAt (scatter s fs vs) k = .ok x) : x = v := by
  induction fs generalizing s vs j with
  | nil => simp at field
  | cons i fields ih =>
    cases vs with
    | nil => simp at val
    | cons u vals =>
      change liveAt (scatter (s.set! i (some u)) fields vals) k = .ok x at read
      cases j with
      | zero =>
        cases field
        cases val
        change k ∉ fields at last
        rw [liveAt,scatter_away last] at read
        exact read_written read
      | succ j => exact ih field val last read

theorem relocated (raw : runOp policy s m op = .ok out) (there : h.relocated? op = some g)
    (before : Located h s v) : Located g out.slots v := by
  unfold Holder.relocated? at there
  split at there
  · rename_i dst fs
    obtain ⟨j,found,someg⟩ := Option.bind_eq_some.mp there
    cases someg
    have hit : fs[j]? = some h.slot := by
      obtain ⟨bound,test,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      simp [bound,beq_iff_eq.mp test]
    obtain ⟨vs,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨inner,assigned,source⟩ := Result.mapM_target read hit
    intro r result
    cases read_written result
    simpa [descend,assigned] using before _ source
  · rename_i src fs
    simp only [guard,bind,pure] at there
    split at there <;> try contradiction
    rename_i eq
    cases beq_iff_eq.mp eq
    split at there <;> try contradiction
    rename_i j rest path
    simp only [Option.some_bind] at there
    obtain ⟨dst,field,there⟩ := Option.bind_eq_some.mp there
    split at there <;> try contradiction
    rename_i last
    cases there
    obtain ⟨payload,read,done⟩ := Result.bind_ok raw
    cases payload <;> try contradiction
    rename_i vs
    cases done
    have sel := before _ read
    rw [path,descend] at sel
    obtain ⟨v0,found,sel⟩ := Option.bind_eq_some.mp sel
    intro r next
    have spare : dst ∉ fs.drop (j+1) := by simpa using last
    cases scatter_read field found spare next
    exact sel
  · contradiction

def part (x : Value) (j : Nat) := descend (Holder.part 0 j).fields x

private theorem intact (old : Located h s v) (same : t[h.slot]? = s[h.slot]?) : Located h t v := by
  intro x hit
  apply old
  simpa only [liveAt, same] using hit

def Unchanged (op : Op) (ok : Bool) (s t : Slots) :=
  ∀ i, CallFrame.keeps {} i ok op → t[i]? = s[i]?

theorem unchangedWord (still : stableIndex idx op ok) (same : Unchanged op ok s t) :
    readArg t idx = readArg s idx := by
  cases idx with
  | lit n => rfl
  | reg i => simp only [readArg,liveAt,same i still]

theorem returns : Unchanged (.call name types args ws) ok s (restoreArgs (moveArgs s args) args values) :=
  fun _ kept => CallFrame.unpassed kept

def Relocation (op : Op) (s t : Slots) :=
  ∀ {h g x}, h.relocated? op = some g → Located h s x → Located g t x

theorem following (loc : h.after? op ok = some g) (before : Located h s y)
    (keep : Unchanged op ok s t) (move : Relocation op s t) : Located g t y := by
  unfold Holder.after? at loc
  split at loc
  · rename_i kept
    cases loc
    exact intact before (keep _ kept)
  · split at loc
    · exact move loc before
    · contradiction

theorem indexed_after (loc : h.indexedAfter? idx op ok = some g) (before : Located h s v)
    (keep : Unchanged op ok s t) (move : Relocation op s t) :
    Located g t v ∧ readArg t idx = readArg s idx := by
  unfold Holder.indexedAfter? at loc
  split at loc
  · exact ⟨following loc before keep move, unchangedWord (by assumption) keep⟩
  · contradiction

theorem keeps_overwrites (known : overwrites? op ok = some slots) (i : Nat) :
    CallFrame.keeps {} i ok op = !slots.contains i := by
  unfold overwrites? at known
  split at known <;> try contradiction
  change ScalarInputs.written ok op = some slots at known
  simp [CallFrame.keeps_empty,ScalarInputs.clobbers,known]

theorem holder_overwrites (known : overwrites? op ok = some slots) (h : Holder) :
    h.payload? op ok = h.after? op ok ∧
    h.after? op ok = if slots.contains h.slot then none else some h := by
  have kept := keeps_overwrites known h.slot
  unfold overwrites? at known
  split at known <;> try contradiction
  simp [Holder.payload?,Holder.after?,Holder.relocated?,kept, *]

end Vive.Core.SlotRestore
