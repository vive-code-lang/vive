-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Rows

/-! At the initializer read the evaluated lower and captured upper
    operands. At the test observe the body's actual index. At the
    increment observe the new word, including any possible wrap. -/
namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

private def opening (r : Range) (s : Slots) : Option Mark := do
  let first ← (readArg s r.first).toOption
  let bound ← (readArg s (.reg r.limit)).toOption
  return .begin first.toNat (endAt r.inclusive bound)

private def Item.receipt (item : Item) (i : Nat) (before : Slots) (sample : Event) (after : Slots) : Option Mark := do
  let .primitive m _ := sample | none
  let index ← (readArg before (.reg i)).toOption
  let src ← (item.input before m).toOption
  let value ← (readArg after (.reg item.dst)).toOption
  return .received index.toNat src value

def Range.directMarks (r : Range) (pc : Nat) (s : Slots) (ok : Bool) (sample : Event) (t : Slots) : List Mark :=
  if pc = r.seed then (opening r s).toList
  else if pc = r.test then
    if !ok then [.exhausted] else
    match readArg s (.reg r.index) with
    | .error _ => []
    | .ok i => .visit i.toNat :: (if r.delayed then [] else [.received i.toNat .index i])
  else if pc = r.advance then
    ((readArg t (.reg r.index)).toOption.map fun i => .advance i.toNat).toList
  else if r.lastTest pc then if ok then [] else [.exhausted]
  else if pc = r.body && ok then
    (r.item.bind (fun item => item.receipt r.index s sample t)).toList
  else []

variable {r : Range}

private theorem seed (first : readArg s r.first = .ok x) (inside : r.index < s.size)
    (apart : r.index ≠ r.limit) :
    let t := s.set! r.index (some (.word x))
    ∃ next, Chain cursor (r.directMarks r.seed s ok sample t) next ∧ r.tracks .ready t next := by
  simp only [Range.directMarks,↓reduceIte,opening,first]
  cases hi : readArg s (.reg r.limit) with
  | error e =>
    refine ⟨cursor,.nil,?_⟩
    intro _ h
    rw [read_limit apart,hi] at h
    cases h
  | ok limit =>
    refine ⟨_,.cons .begin .nil,?_⟩
    intro b read
    rw [read_limit apart,hi] at read
    cases read
    exact ⟨x,read_index inside x,rfl⟩

private theorem test (later : r.test ≠ r.seed) (inv : r.tracks .ready s cursor)
    (left : readArg s (.reg r.index) = .ok i) (right : readArg s (.reg r.limit) = .ok b) :
    ∃ next, Chain cursor (r.directMarks r.test s (decide (i.toNat < endAt r.inclusive b)) sample s) next ∧
      r.tracks (if i.toNat < endAt r.inclusive b then (if r.delayed then .binding else .running) else .outside) s next := by
  obtain ⟨_,held,rfl⟩ := inv b right
  cases Except.ok.inj (left.symm.trans held)
  simp only [Range.directMarks,later,↓reduceIte,left]
  by_cases yes : i.toNat < endAt r.inclusive b
  · simp only [yes,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split
    · exact ⟨_,.cons (.visit yes) .nil,⟨i,b,left,right,yes,rfl⟩⟩
    · exact ⟨_,.cons (.visit yes) (.cons (.received yes (by simp [Input.at])) .nil),⟨i,b,left,right,yes,rfl⟩⟩
  · simp only [yes,decide_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,.cons (.exhausted (by omega)) .nil,trivial⟩

private theorem bindItem (first : r.body ≠ r.seed) (second : r.body ≠ r.test) (third : r.body ≠ r.advance)
    (notLast : ¬r.lastTest r.body)
    (binds : r.item = some item) (inside : item.dst < s.size)
    (ran : Performs g dec policy s (item.op r.index) sample ok t)
    (stable : r.stable (item.op r.index)) (inv : r.tracks .binding s cursor) :
    ∃ next, Chain cursor (r.directMarks r.body s ok sample t) next ∧
      r.tracks (if ok then .running else .outside) t next := by
  simp only [Range.directMarks,first,second,third,notLast,↓reduceIte,binds]
  cases ok
  · exact ⟨cursor,.nil,trivial⟩
  · obtain ⟨i,upper,held,limit,lt,rfl⟩ := inv
    obtain ⟨m,src,w,input,correct,rfl,_,out⟩ := item.delivered ran held inside
    obtain ⟨idx,endpoint⟩ := Bool.and_eq_true_iff.mp stable
    simp only [Bool.and_true,decide_true,↓reduceIte,Option.bind,Item.receipt,held,input,out,Except.toOption]
    exact ⟨_,.cons (.received lt correct) .nil,
      i,upper,(stableWord ran idx).trans held,(stableWord ran endpoint).trans limit,lt,rfl⟩

private theorem advance (afterSeed : r.advance ≠ r.seed) (afterTest : r.advance ≠ r.test)
    (inv : r.tracks (if r.inclusive then .advancing else .running) s cursor)
    (performed : Performs g dec policy s (.bin .add r.index (.reg r.index) (.lit 1)) sample ok t)
    (inside : r.index < s.size) (apart : r.index ≠ r.limit) :
    ∃ next, Chain cursor (r.directMarks r.advance s ok sample t) next ∧ r.tracks .ready t next := by
  have safe : r.tracks .advancing s cursor := by
    cases h : r.inclusive <;> simpa [Range.tracks,endAt,h] using inv
  obtain ⟨i,b,held,limit,before,rfl⟩ := safe
  change i.toNat < b.toNat at before
  have within : i.toNat < endAt r.inclusive b := by unfold endAt; split <;> omega
  have inc : (i+1).toNat = i.toNat+1 := by
    rw [UInt64.toNat_add]
    have := b.toNat_lt
    change (i.toNat+1) % (2^64) = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [next_index performed held]
  simp only [Range.directMarks,afterSeed,afterTest,↓reduceIte,read_index inside,Except.toOption,Option.map,inc]
  refine ⟨_,.cons (.advance within) .nil,?_⟩
  intro b' h
  rw [read_limit apart,limit] at h
  cases h
  exact ⟨i+1,read_index inside (i+1),by rw [inc]⟩

private theorem Valid.directStep {size : Nat} (valid : Valid r p size) (rule : r.directControl p pc phase)
    (site : p.read pc = some (.step op yes no)) (width : s.size = size)
    (performed : Performs p.graph dec policy s op sample ok t) (inv : r.tracks phase s cursor) :
    ∃ next, Chain cursor (r.directMarks pc s ok sample t) next ∧ r.tracks (r.directAfter pc op ok phase) t next := by
  have inside : r.index < s.size := width.symm ▸ valid.reserved.1
  have apart := valid.reserved.2.1
  unfold Range.directControl at rule
  unfold Range.directAfter
  by_cases start : pc = r.seed
  · simp only [if_pos start,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,_,_⟩ := rule
    obtain ⟨x,read,rfl⟩ := set_index performed
    simp only [start,↓reduceIte]
    exact seed read inside apart
  by_cases guard : pc = r.test
  · simp only [if_neg start,if_pos guard,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,rfl,_,_⟩ := rule
    obtain ⟨i,b,x,y,rfl,rfl⟩ := test_index r.inclusive performed
    subst pc
    simp only [start,↓reduceIte,decide_eq_true_eq]
    exact test start inv x y
  by_cases add : pc = r.advance
  · simp only [if_neg start,if_neg guard,if_pos add,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,rfl,_,_⟩ := rule
    subst pc
    simp only [start,guard,↓reduceIte]
    exact advance start guard inv performed inside apart
  by_cases last : r.lastTest pc
  · simp only [if_neg start,if_neg guard,if_neg add,if_pos last,site,Option.some.injEq,IR.Instruction.step.injEq] at rule
    obtain ⟨rfl,rfl,_,_⟩ := rule
    obtain ⟨i,b,x,y,rfl,rfl⟩ := test_index false performed
    obtain ⟨_,_,held,limit,within,rfl⟩ := inv
    cases Except.ok.inj (x.symm.trans held)
    cases Except.ok.inj (y.symm.trans limit)
    simp only [Range.directMarks,start,guard,add,last,↓reduceIte,decide_eq_true_eq]
    by_cases more : i.toNat < endAt false b
    · simp only [more,↓reduceIte]
      exact ⟨_,.nil,i,b,x,y,more,rfl⟩
    · simp only [more,↓reduceIte]
      have incl := (Bool.and_eq_true_iff.mp last).1
      have done : i.toNat+1 = endAt r.inclusive b := by
        simp [endAt,incl] at more within ⊢
        omega
      exact ⟨_,.cons (.last done) .nil,trivial⟩
  by_cases bind_ : pc = r.body ∧ r.item.isSome
  · obtain ⟨rfl,has⟩ := bind_
    cases item : r.item with
    | none => simp [item] at has
    | some value =>
      have selected : value ∈ r.item.toList := by simp [item]
      simp only [if_neg start,if_neg guard,if_neg add,if_neg last,↓reduceIte] at rule
      obtain ⟨rfl,kept,same⟩ := rule value selected
      simp only [site,Option.bind_some, Option.some.injEq] at same
      cases same
      obtain ⟨_,_,_,_,_,_,out,_⟩ := valid.reserved
      have fits : value.dst < s.size := width.symm ▸ (out value selected).1
      simp only [start,guard,add,last,has,and_self,↓reduceIte]
      exact bindItem start guard add last item fits performed kept inv
  have silent : r.directMarks pc s ok sample t = [] := by
    simp only [Range.directMarks,start,guard,add,last,↓reduceIte]
    by_cases b : pc = r.body
    · have empty : r.item = none := by cases e : r.item <;> simp_all
      simp [empty]
    · simp [b]
  simp only [silent,start,guard,add,if_neg last,bind_,↓reduceIte]
  refine ⟨cursor,.nil,?_⟩
  split
  · exact r.tracks_stable inv performed (by assumption)
  · trivial

def Range.normalMarks (r : Range) (pc : Nat) (s : Slots) (ok : Bool) (sample : Event) (t : Slots) : List Mark :=
  match r.rowAt pc with
  | some (row,point) => point.trace r row s ok t
  | none => r.directMarks pc s ok sample t

private theorem Valid.normalStep {size : Nat} (valid : Valid r p size) (rule : r.normalControl p pc phase)
    (site : p.read pc = some (.step op yes no)) (width : s.size = size)
    (performed : Performs p.graph dec policy s op sample ok t) (inv : r.tracks phase s cursor) :
    ∃ next, Chain cursor (r.normalMarks pc s ok sample t) next ∧ r.tracks (r.normalAfter pc op ok phase) t next := by
  cases at_ : r.rowAt pc <;> simp only [Range.normalControl,at_] at rule <;> simp only [Range.normalMarks,Range.normalAfter,at_]
  · exact valid.directStep rule site width performed inv
  · simp only [site,Option.bind_some,instructionOp,Option.some.injEq] at rule
    obtain ⟨phase,eq⟩ := rule
    cases Option.some.inj eq
    exact valid.rowStep at_ phase width performed inv

/-- A designated call has received the current index when its
    invocation returns. A failed window preflight never enters the callee. -/
def Range.callMarks (r : Range) (slots : Slots) (sample : Event) :=
  match sample,readArg slots (.reg r.index) with
  | .returned ..,.ok i => [Mark.received i.toNat .index i]
  | _,_ => []

def Range.marks (r : Range) (pc : Nat) (s : Slots) (ok : Bool) (sample : Event) (t : Slots) : List Mark :=
  if r.delivery.watches (targetEvent sample) then r.callMarks s sample
  else r.normalMarks pc s ok sample t

theorem Range.opened (picked : r.delivery = .call name)
    (hit : .begin lo hi ∈ r.marks pc s ok sample t) :
    ∃ a b, pc = r.seed ∧ readArg s r.first = .ok a ∧ readArg s (.reg r.limit) = .ok b ∧
      lo = a.toNat ∧ hi = endAt r.inclusive b := by
  unfold marks at hit
  split at hit
  · unfold callMarks at hit
    split at hit <;> simp at hit
  have noRow : r.rowAt pc = none := by simp [Range.rowAt,Range.row,picked]
  simp only [normalMarks,noRow,directMarks] at hit
  split at hit
  · rename_i seed
    cases x : readArg s r.first <;> cases y : readArg s (.reg r.limit) <;>
      simp [opening,x,y,Except.toOption] at hit
    exact ⟨_,_,seed,rfl,rfl,hit⟩
  split at hit
  · cases ok <;> cases z : readArg s (.reg r.index) <;> simp [z,delayed,picked] at hit
  split at hit
  · cases z : readArg t (.reg r.index) <;> simp [z,Except.toOption] at hit
  cases ok <;> simp [item,picked] at hit <;> split at hit <;> simp at hit

def returnedTo (target : String) : Event → Bool
  | .returned call .. => call.name == target
  | _ => false

private theorem normalIndices (picked : r.delivery = .call n) :
    positions .binder (r.normalMarks pc s ok sample t) = [] := by
  have noRow : r.rowAt pc = none := by simp [Range.rowAt,Range.row,picked]
  simp only [Range.normalMarks,noRow,Range.directMarks]
  split
  · cases x : readArg s r.first <;> cases y : readArg s (.reg r.limit) <;>
      simp [opening,x,y,positions,Mark.position,Except.toOption]
  split
  · cases ok <;> cases z : readArg s (.reg r.index) <;>
      simp [z,Range.delayed,picked,positions,Mark.position,Except.toOption]
  split
  · cases z : readArg t (.reg r.index) <;> simp [z,positions,Mark.position,Except.toOption]
  cases ok <;> simp [Range.item,picked,positions,Mark.position] <;> split <;> simp

theorem Range.callbackPositions (picked : r.delivery = .call n) :
    positions .binder (r.marks pc s ok sample t) =
      if returnedTo n sample then ((readArg s (.reg r.index)).toOption.map UInt64.toNat).toList else [] := by
  have normal := normalIndices (pc := pc) (s := s) (ok := ok) (sample := sample) (t := t) picked
  unfold marks
  cases sample <;> simp only [targetEvent,returnedTo,picked,Delivery.watches,Bool.false_eq_true,↓reduceIte]
  case declined call =>
    split
    · simp [callMarks]
    · exact normal
  case returned call status slots =>
    by_cases chosen : call.name = n
    · cases x : readArg s (.reg r.index) <;> simp [callMarks,chosen,x,positions,Mark.position,Except.toOption]
    · simpa [chosen] using normal
  all_goals exact normal

private theorem dispatch (performed : Performs g dec policy s op sample ok t) (watched : r.delivery.watches (targetEvent sample))
    (stable : r.stable op) (inv : r.tracks .binding s cursor) :
    ∃ next, Chain cursor (r.callMarks s sample) next ∧ r.tracks (if ok then .running else .outside) t next := by
  obtain ⟨i,b,x,y,before,rfl⟩ := inv
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp stable
  have next : r.tracks (if ok then .running else .outside) t (.inside i.toNat (endAt r.inclusive b)) := by
    cases ok
    · trivial
    · exact ⟨i,b,(stableWord performed left).trans x,(stableWord performed right).trans y,before,rfl⟩
  cases performed with
  | primitive _ | denied _ | scheduled _ => simp [targetEvent] at watched
  | declined _ => exact ⟨_,.nil,trivial⟩
  | returned _ =>
    simp only [Range.callMarks,x]
    exact ⟨_,.cons (.received before (by simp [Input.at])) .nil,next⟩

theorem Valid.step {size : Nat} (valid : Valid r p size) (reached : r.reached p pc phase)
    (site : p.read pc = some (.step op yes no)) (width : s.size = size)
    (performed : Performs p.graph dec policy s op sample ok t) (inv : r.tracks phase s cursor) :
    ∃ next, Chain cursor (r.marks pc s ok sample t) next ∧ r.tracks (r.after pc op ok phase) t next := by
  obtain ⟨rule,call⟩ := valid.control pc phase reached
  unfold Range.marks Range.after
  rw [←targets performed]
  by_cases reads : r.delivery.watches (targetEvent sample)
  · simp [Range.dispatch,site,←targets performed,reads] at call
    obtain ⟨rfl,held⟩ := call
    simp only [reads,↓reduceIte]
    exact dispatch performed reads held inv
  · simp only [reads,↓reduceIte]
    exact valid.normalStep rule site width performed inv

end Vive.Compiler.Correspondence.Iteration
