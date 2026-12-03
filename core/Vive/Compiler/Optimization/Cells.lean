-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.StorageFlow
import Vive.Analysis.ForwardLoads

/-! Validate forwarding the result of a completed word access. The
observation includes the concrete cell and a second place to read its
contents. Changes to the owner, index or saved word invalidate it. -/

namespace Vive.Compiler.Optimization.Cells
open Core Reference Correspondence.Frame
open Analysis.ForwardLoads (Cell)
abbrev Facts := List Cell

def Snapshot (c : Cell) (s : Slots) :=
  ∃ cells i v, readWords s c.owner = .ok cells ∧ readArg s c.index = .ok i ∧
    cells[i.toNat]? = some v ∧ readArg s c.value = .ok v

abbrev Holds := Flow.Holds Snapshot

private def keep (f : Nat → Bool) : Arg → Bool
  | .lit _ => true
  | .reg i => f i

private theorem arg_same (test : keep f a) (preserved : ∀ i, f i = true → t[i]? = s[i]?) :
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

private theorem arg_write (preserved : keep (d != ·) a) : readArg (s.set! d v) a = readArg s a :=
  arg_same preserved (fun i h => Range.set_other d v i (by simpa [ne_comm] using h))

private theorem loaded (raw : runOp policy s m (.load d src k) = .ok out)
    (ok : out.ok) (bound : d < s.size) (other : d ≠ src) (safe : keep (d != ·) k) :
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
    (ok : out.ok) (bound : src < s.size) (index : keep (src != ·) k) (saved : keep (src != ·) val) :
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

private def capture (size : Nat) (_ : Facts) (op : Op) (ok : Bool) : Option Cell :=
  match op with
  | .load d src i => if ok ∧ d < size ∧ d ≠ src ∧ keep (d != ·) i then some ⟨src,i,.reg d⟩ else none
  | .store src i v => if ok ∧ src < size ∧ keep (src != ·) i ∧ keep (src != ·) v then some ⟨src,i,v⟩ else none
  | _ => none

private def tracker : Flow.Tracker Cell where
  meaning := Snapshot
  keep := fun f c => f c.owner && keep f c.index && keep f c.value
  same := by
    intro f c s t all test prior
    simp only [Bool.and_eq_true] at all
    simpa only [Snapshot,words_same (test _ all.1.1),arg_same all.1.2 test,arg_same all.2 test] using prior
  capture
  captured := by
    intro _ _ _ _ _ _ _ raw _ hit
    unfold capture at hit
    split at hit <;> try contradiction
    all_goals
      split at hit <;> try contradiction
      rename_i known
      obtain ⟨ok,range,a,b⟩ := known
      cases hit
    · exact loaded raw ok range a b
    · exact stored raw ok range a b
  passive := by
    intro _ _ _ _ other
    unfold capture
    split <;> first | rfl | contradiction

def infer := tracker.infer

abbrev Table := Thunk (Option (Array (Option Facts)))

def table (plan : Thunk CallFrame.Plan) (q : CheckedProc) : Table := Thunk.mk fun _ => infer plan q

def atPC (t : Table) (pc : Nat) := Thunk.mk fun _ => Flow.row t.get pc

theorem onVisit (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds (atPC (table plan q) pc).get slots :=
  tracker.onVisit path arity

theorem knowledge (checked : CallFrame.validates p plan.get) (path : Provider.History p policy supplied q start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds (Flow.row (infer plan q) pc) slots :=
  tracker.knowledge checked path arity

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
