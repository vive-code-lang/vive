-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Dispatch
import ViveProofs.Diagnostics.Ordered

/-! VC-018. A dispatch expands into a jump at the authored PC and
    labeled tests and calls at the end of the body. We identify the
    input site of each generated instruction and the earliest failed
    dispatch when expansion is rejected. -/
namespace ViveProofs.Diagnostics.Dispatch
open Vive.Core Check.Dispatch

/-- The blocks associated with an original PC. -/
structure Plan where
  pc : Nat
  source : Line
  blocks : Array (Block source.location)

private def readAt (scope : ProcedureScope) (p : Proc) (pc : Nat) (site : Line) : Result Plan := do
  let blocks ← Check.atSource site.location (expand scope p pc site)
  return ⟨pc,site,blocks⟩

def read (scope : ProcedureScope) (p : Proc) (pc : Nat) := readAt scope p pc p.body[pc]!

def applyPlan (body : Proc) (plan : Plan) := install body plan.pc plan.source plan.blocks

private def visit (scope : ProcedureScope) (p : Proc) (pc : Nat) (body : Proc) : Result (ForInStep Proc) := do
  return .yield (applyPlan body (← read scope p pc))

private theorem loop (scope : ProcedureScope) (p : Proc) :
    Check.dispatch scope p = forIn (List.range p.body.size) p (visit scope p) := by
  simp only [Check.dispatch,bind_pure,pure_bind,Std.Range.forIn'_eq_forIn'_range']
  unfold forIn
  apply List.forIn'_congr (by simp [List.range_eq_range']) rfl
  intro i hi body
  have inside : i < p.body.size := List.mem_range.mp hi
  rw [visit,read,getElem!_pos p.body i inside]
  simp only [readAt,applyPlan,bind_assoc,pure_bind]

private theorem sequence (scope : ProcedureScope) (p initial : Proc) (pcs : List Nat) :
    forIn pcs initial (visit scope p) =
      (pcs.mapM (read scope p)).map (fun plans => plans.foldl applyPlan initial) := by
  induction pcs generalizing initial with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons,List.mapM_cons]
    unfold visit
    cases read scope p i <;> simp [bind,Except.bind,pure,Except.pure,Except.map]
    change forIn is _ (visit scope p) = _
    rw [ih]
    cases is.mapM (read scope p) <;> rfl

/-- Checks are equivalent to reading every plan in source order, then
    installing the plans without changing the site indices. -/
theorem dispatch_eq (scope : ProcedureScope) (p : Proc) :
    Check.dispatch scope p =
      ((List.range p.body.size).mapM (read scope p)).map (fun plans => plans.foldl applyPlan p) := by
  rw [loop,sequence]

theorem first_error_iff (scope : ProcedureScope) (p : Proc) :
    Check.dispatch scope p = .error message ↔ ∃ pc, FirstError (read scope p) (List.range p.body.size) pc message := by
  rw [dispatch_eq, ← list_error_iff]
  cases (List.range p.body.size).mapM (read scope p) <;> simp [Except.map]


def IsDispatch (line : Line) :=
  ∃ op tag rest, line.words = op :: tag :: "in" :: rest ∧ (op = "dispatch" ∨ op = "taildispatch")

private theorem ordinary (line : Line) (h : ¬ IsDispatch line) :
    expand scope p i line = .ok #[] := by
  unfold expand
  split
  · rename_i op tag rest found
    have no : op ≠ "dispatch" ∧ op ≠ "taildispatch" :=
      ⟨fun yes => h ⟨op,tag,rest,found,.inl yes⟩,fun yes => h ⟨op,tag,rest,found,.inr yes⟩⟩
    simp [no,pure,Except.pure]
  · rfl

/-- The first rejection contains the entire underlying error and the
    reported location belongs to the failing input instruction. -/
theorem reported (scope : ProcedureScope) (p : Proc) (bad : Check.dispatch scope p = .error message) :
    ∃ pc site reason, FirstError (read scope p) (List.range p.body.size) pc message ∧
      p.body[pc]? = some site ∧ IsDispatch site ∧ expand scope p pc site = .error reason ∧
      message = s!"{site.location}: {reason}" := by
  obtain ⟨pc,err⟩ := (first_error_iff scope p).mp bad
  obtain ⟨j,at_,failure⟩ := err.item
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have inside : pc < p.body.size := by simpa using bound
  simp only [List.getElem_range] at failure
  rw [read,getElem!_pos p.body pc inside] at failure
  unfold readAt Check.atSource at failure
  cases cause : expand scope p pc p.body[pc] <;> simp [cause,Except.mapError,bind,Except.bind,pure,Except.pure] at failure
  refine ⟨pc,_,_,err,getElem?_pos p.body pc inside,?_,cause,failure.symm⟩
  apply Classical.byContradiction
  intro h
  rw [ordinary _ h] at cause
  contradiction


private theorem read_inputs (found : read scope p i = .ok plan) : plan.pc = i ∧ plan.source = p.body[i]! := by
  unfold read readAt at found
  obtain ⟨_,_,eq⟩ := Result.bind_ok found
  cases eq
  exact ⟨rfl,rfl⟩

private theorem read_all (pcs : List Nat) (found : pcs.mapM (read scope p) = .ok plans) :
    plans.map Plan.pc = pcs ∧ plans.map Plan.source = pcs.map (fun pc => p.body[pc]!) := by
  induction pcs generalizing plans with
  | nil => cases found; exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    rw [List.mapM_cons] at found
    obtain ⟨_,checked,found⟩ := Result.bind_ok found
    obtain ⟨_,later,eq⟩ := Result.bind_ok found
    cases eq
    simp [read_inputs checked,ih later]

/-- The replacement at the original PC is a jump to the first test.
    For other operations the original line remains at its PC. -/
def Plan.entry (plan : Plan) : Line :=
  match plan.blocks[0]? with
  | none => plan.source
  | some first => {plan.source with content := ["jump",first.label]}

def Plan.generated (plan : Plan) := plan.blocks.toList.map (·.line)

theorem Plan.entry_location (plan : Plan) : plan.entry.location = plan.source.location := by
  unfold entry; split <;> rfl

theorem Plan.generated_location (plan : Plan) (member : line ∈ plan.generated) :
    line.location = plan.source.location := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp member
  exact b.located

private theorem applied (plan : Plan) (pc : plan.pc = done.length)
    (before : p.body.toList = done ++ plan.source :: rest) :
    (applyPlan p plan).body.toList = done ++ plan.entry :: rest ++ plan.generated := by
  unfold applyPlan install Plan.entry Plan.generated
  cases hit : plan.blocks[0]? with
  | none =>
    have empty : plan.blocks = #[] := Array.size_eq_zero_iff.mp (by simpa using Array.getElem?_eq_none_iff.mp hit)
    simpa [empty] using before
  | some entry =>
    simp [pc,before,Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,List.set_append_right]

private theorem installed (plans : List Plan) (body : Proc) (done pending : List Line)
    (rows : body.body.toList = done ++ plans.map Plan.source ++ pending)
    (pcs : plans.map Plan.pc = List.range' done.length plans.length) :
    (plans.foldl applyPlan body).body.toList =
      done ++ plans.map Plan.entry ++ pending ++ plans.flatMap Plan.generated := by
  induction plans generalizing body done pending with
  | nil => simpa using rows
  | cons plan plans ih =>
    obtain ⟨first,rest⟩ := List.cons.inj pcs
    have update := applied plan first (p := body) (rest := plans.map Plan.source ++ pending) (by simpa using rows)
    have result := ih (applyPlan body plan) (done ++ [plan.entry]) (pending ++ plan.generated)
      (by simpa using update) (by simpa using rest)
    simpa using result

private theorem source_rows (p : Proc) :
    (List.range p.body.size).map (fun pc => p.body[pc]!) = p.body.toList := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  have inside : i < p.body.size := by simpa using hi
  simp [getElem!_pos p.body i inside]

/-- An exact layout for the body the compiler emits. Each original
    PC has its own plan. Generated instructions follow all original
    PCs, grouped in the order of their source statements. -/
theorem layout (found : Check.dispatch scope p = .ok out) :
    ∃ plans, (List.range p.body.size).mapM (read scope p) = .ok plans ∧
      plans.map Plan.pc = List.range p.body.size ∧ plans.map Plan.source = p.body.toList ∧
      out.body.toList = plans.map Plan.entry ++ plans.flatMap Plan.generated := by
  rw [dispatch_eq] at found
  cases read_ : (List.range p.body.size).mapM (read scope p) with
  | error => simp [read_,Except.map] at found
  | ok plans =>
    simp [read_,Except.map] at found
    subst out
    obtain ⟨indices,rows⟩ := read_all _ read_
    rw [source_rows] at rows
    refine ⟨plans,rfl,indices,rows,?_⟩
    have size : plans.length = p.body.size := by simpa using congrArg List.length indices
    simpa using installed plans p [] [] (by simp [rows]) (by simpa [List.range_eq_range',size] using indices)


/-- The emitted instruction at each authored PC keeps that PC's
    location, including new jumps to dispatch tests. -/
theorem original_location {i : Nat} (found : Check.dispatch scope p = .ok out) (at_ : p.body[i]? = some line) :
    out.body[i]?.map (·.location) = some line.location := by
  obtain ⟨plans,_,_,rows,emitted⟩ := layout found
  rw [←Array.getElem?_toList,←rows,List.getElem?_map] at at_
  obtain ⟨plan,hit,rfl⟩ := Option.map_eq_some'.mp at_
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [←Array.getElem?_toList,emitted,List.getElem?_append_left (by simpa using inside),List.getElem?_map,hit]
  simp [plan.entry_location]

private theorem read_member (pcs : List Nat) (read_ : pcs.mapM (read scope p) = .ok plans)
    (member : plan ∈ plans) : plan.pc ∈ pcs ∧ read scope p plan.pc = .ok plan := by
  induction pcs generalizing plans with
  | nil => cases read_; simp at member
  | cons i rest ih =>
    rw [List.mapM_cons] at read_
    obtain ⟨_,checked,found⟩ := Result.bind_ok read_
    obtain ⟨_,later,eq⟩ := Result.bind_ok found
    cases eq
    rcases List.mem_cons.mp member with rfl | member
    · rw [(read_inputs checked).1]
      exact ⟨by simp,checked⟩
    · obtain ⟨inc,ok⟩ := ih later member
      exact ⟨List.mem_cons_of_mem _ inc,ok⟩

/-- Recover the source dispatch responsible for any additional instruction
    in the emitted body, including tests, calls and tail returns. -/
theorem generated_location (found : Check.dispatch scope p = .ok out)
    (added : p.body.size ≤ pc) (at_ : out.body[pc]? = some line) :
    ∃ plan, p.body[plan.pc]? = some plan.source ∧ IsDispatch plan.source ∧
      read scope p plan.pc = .ok plan ∧ line ∈ plan.generated ∧ line.location = plan.source.location := by
  obtain ⟨plans,read_,indices,rows,emitted⟩ := layout found
  have size : plans.length = p.body.size := by simpa using congrArg List.length indices
  rw [←Array.getElem?_toList,emitted,List.getElem?_append_right (by simpa [size] using added)] at at_
  obtain ⟨plan,member,generated⟩ := List.mem_flatMap.mp (List.mem_of_getElem? at_)
  obtain ⟨inc,ok⟩ := read_member _ read_ member
  have inside : plan.pc < p.body.size := List.mem_range.mp inc
  have source := (read_inputs ok).2
  have pos : p.body[plan.pc]? = some plan.source := by rw [source, getElem!_pos p.body _ inside, getElem?_pos p.body _ inside]
  refine ⟨plan,pos,?_,ok,generated,plan.generated_location generated⟩
  apply Classical.byContradiction
  intro h
  rw [read, ←source] at ok
  simp [readAt, ordinary _ h, Check.atSource, Except.mapError, bind, Except.bind, pure, Except.pure] at ok
  have empty := congrArg Plan.generated ok
  rw [←empty] at generated
  simp [Plan.generated] at generated

end ViveProofs.Diagnostics.Dispatch
