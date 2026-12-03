-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.StorageFlow
import Vive.Analysis.ForwardLoads

/-! Validate forwarding the result of a completed word access. The
observation includes the concrete cell and a second place to read its
contents. Changes to the owner, index or saved word invalidate it. -/

namespace Vive.Compiler.Optimization.Cells
open Core Reference Correspondence.Frame
open Analysis.ForwardLoads (Cell)

def Snapshot (c : Cell) (s : Slots) :=
  ∃ cells i v, readWords s c.owner = .ok cells ∧ readArg s c.index = .ok i ∧
    cells[i.toNat]? = some v ∧ readArg s c.value = .ok v

inductive Fact where
  | cell (snapshot : Cell)
  | alias (binding : Nat × Arg)
  deriving DecidableEq

abbrev Facts := List Fact

def Fact.cell? : Fact → Option Cell
  | .cell c => some c
  | _ => none

def Fact.alias? : Fact → Option (Nat × Arg)
  | .alias h => some h
  | _ => none

private def means : Fact → Slots → Prop
  | .cell c,s => Snapshot c s
  | .alias (i,src),s => liveAt s i = Homes.meaning s src

abbrev Holds := Flow.Holds means

private theorem bindings (ok : Holds fs s) : Homes.Holds (fs.filterMap Fact.alias?) s := by
  intro pair hit
  obtain ⟨fact,member,same⟩ := List.mem_filterMap.mp hit
  cases fact <;> cases same
  exact ok _ member

private theorem snapshots (ok : Holds fs s) : Flow.Holds Snapshot (fs.filterMap Fact.cell?) s := by
  intro c hit
  obtain ⟨fact,member,same⟩ := List.mem_filterMap.mp hit
  cases fact <;> cases same
  exact ok _ member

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

private def capture (size : Nat) (op : Op) (ok : Bool) : Option Cell :=
  match op with
  | .load d src i => if ok ∧ d < size ∧ d ≠ src ∧ keep (d != ·) i then some ⟨src,i,.reg d⟩ else none
  | .store src i v => if ok ∧ src < size ∧ keep (src != ·) i ∧ keep (src != ·) v then some ⟨src,i,v⟩ else none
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
private def access (size : Nat) (fs : Facts) (op : Op) (ok : Bool) : List Cell :=
  let first := (capture size op ok).toList
  let resolved := Homes.mapReads (Homes.original (fs.filterMap Fact.alias?)) op
  if resolved = op then first else first ++ (capture size resolved ok).toList

private theorem accessed (raw : runOp policy s m op = .ok out) (prior : Holds fs s)
    (hit : c ∈ access s.size fs op out.ok) : Snapshot c out.slots := by
  unfold access at hit
  dsimp only at hit
  split at hit
  · exact capture_valid raw (Option.mem_toList.mp hit)
  rcases List.mem_append.mp hit with a|b
  · exact capture_valid raw (Option.mem_toList.mp a)
  apply capture_valid (hit := Option.mem_toList.mp b)
  rw [Homes.run_mapReads (fun a => (Homes.original_reads (bindings prior) a).1)
    (fun a => (Homes.original_reads (bindings prior) a).2),raw]

private def observations (size : Nat) (fs : Facts) (op : Op) (ok : Bool) : Facts :=
  match op with
  | .load .. | .store .. => (access size fs op ok).map Fact.cell
  | .set .. | .scalar _ (.copy _) => (Homes.record size op []).map Fact.alias
  | _ => []

private theorem before (f : Nat → Bool) (x : Arg) (test : keep f x)
    (seen : ∀ i, f i → t[i]? = s[i]?) : Homes.meaning t x = Homes.meaning s x := by
  cases x <;> first | rfl | simp only [Homes.meaning,liveAt,seen _ test]

private def tracker : Flow.Tracker Fact where
  meaning := means
  keep := fun f => fun
    | .cell c => f c.owner && keep f c.index && keep f c.value
    | .alias (d,x) => f d && keep f x
  same := by
    intro f fact s t all test prior
    cases fact <;> simp only [Bool.and_eq_true] at all
    · simpa only [means,Snapshot,words_same (test _ all.1.1),arg_same all.1.2 test,arg_same all.2 test] using prior
    · simpa only [means,liveAt,test _ all.1,before f _ all.2 test] using prior
  capture := observations
  captured := by
    intro _ _ _ _ _ _ _ raw prior hit
    unfold observations at hit
    split at hit <;> try contradiction
    all_goals
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
      first
      | exact accessed raw prior mem
      | exact Homes.recorded (by simp [Homes.Holds]) raw _ mem
  passive := by
    intro _ _ _ _ other
    unfold observations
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
  ((facts.filterMap Fact.cell?).find? fun c => c.owner == owner && Homes.sameWord aliases c.index index).map Cell.value

theorem forwarded (known : Holds facts s) (words : Homes.Holds aliases s) (hit : select facts aliases owner index = some value) :
    runOp policy s mem (.set dst value) = runOp policy s mem (.load dst owner index) := by
  obtain ⟨cell,found,rfl⟩ := Option.map_eq_some.mp hit
  have test := List.find?_some found
  obtain ⟨fromOwner,fromIndex⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨cells,i,v,read,num,cellVal,val⟩ := snapshots known _ (List.mem_of_find?_eq_some found)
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
