-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Outcome

/-!
# Trap cleanup for an owning aggregate

A product contributes the duties of its owning fields, in reverse
field order. A variant contributes the fields of just the active
alternative. Tag inspections can occur between terminals when an
outer aggregate is opened after a more recent owner is settled.
The checked continuations of each terminal both carry the trap.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

inductive Unwind where
  | done
  | unsupported (why : String)
  | one (duty : Duty) (rest : Unwind)
  | test (guard : Test) (next : Bool → Unwind)

def Unwind.protocol : Unwind → Protocol
  | .done => .returns false []
  | .unsupported why => .unsupported why
  | .one d rest => .call d.finish.name d.actual fun _ => rest.protocol
  | .test t k => .test t fun b => (k b).protocol

def Unwind.active (env : Tape) : Unwind → Option (List Held)
  | .done => some []
  | .unsupported _ => none
  | .one d rest => (rest.active env).map (d.held env :: ·)
  | .test t k => (t.value env).bind fun b => (k b).active env

/-- The selected alternatives determine every value passed to a
terminal. Completing this sequence takes the trap exit. -/
theorem Unwind.finalized (seen : Accepts env ok out (Unwind.protocol plan) calls) :
    ok = false ∧ ∃ owners, plan.active env = some owners ∧ Finalized owners calls := by
  induction plan generalizing calls with
  | done => cases seen; exact ⟨rfl,[],rfl,.nil⟩
  | unsupported => cases seen
  | one d _ ih =>
    cases seen with
    | call target args rest =>
      obtain ⟨no,owners,selected,done⟩ := ih rest
      exact ⟨no,d.held env :: owners,by simp [active,selected],.cons target (args _ (List.mem_cons_self ..)) done⟩
  | test t k ih =>
    cases seen with
    | test value rest =>
      obtain ⟨no,owners,selected,done⟩ := ih _ rest
      exact ⟨no,owners,by simp [active,value,selected],done⟩

/-- Select just the alternatives encountered before the next terminal.
No later tag needs to be readable at this point. -/
inductive Unwind.Reaches (env : Tape) : Unwind → List Held → Held → Prop where
  | here : Reaches env (.one d rest) [] (d.held env)
  | one (more : Reaches env rest before next) : Reaches env (.one d rest) (d.held env :: before) next
  | test (value : t.value env = some b) (more : Reaches env (k b) before next) :
      Reaches env (.test t k) before next

theorem Unwind.requested (seen : Allows env (.request name args) (Unwind.protocol plan) calls) :
    ∃ before next, plan.Reaches env before next ∧ Finalized before calls ∧
      name = next.finish.name ∧ args[next.finish.input]! = next.owner := by
  induction plan generalizing calls with
  | done | unsupported => cases seen
  | one d _ ih =>
    cases seen with
    | request given => exact ⟨[],_,.here,.nil,rfl,given _ (List.mem_cons_self ..)⟩
    | call target given rest =>
      obtain ⟨_,_,next,done,expected,value⟩ := ih rest
      exact ⟨_,_,.one next,.cons target (given _ (List.mem_cons_self ..)) done,expected,value⟩
  | test t k ih =>
    cases seen with
    | test choice rest =>
      obtain ⟨_,_,next,done,expected,value⟩ := ih _ rest
      exact ⟨_,_,.test choice next,done,expected,value⟩

theorem Unwind.next (selected : Unwind.active env plan = some owners)
    (seen : Allows env (.request name args) (Unwind.protocol plan) calls) :
    NextTerminal owners calls name args := by
  induction plan generalizing calls owners with
  | done | unsupported => cases seen
  | one d _ ih =>
    simp only [active,Option.map_eq_some'] at selected
    obtain ⟨rest,has,rfl⟩ := selected
    cases seen with
    | request value => exact ⟨_,rfl,.nil,rfl,value _ (List.mem_cons_self ..)⟩
    | call target given tail =>
      obtain ⟨held,at_,done,expected,value⟩ := ih has tail
      exact ⟨held,at_,.cons target (given _ (List.mem_cons_self ..)) done,expected,value⟩
  | test t k ih =>
    cases seen with
    | test value rest =>
      simp only [active,value,Option.bind_some] at selected
      exact ih _ selected rest

theorem Unwind.noIteration (seen : Arrives env values (Unwind.protocol plan) calls) : False := by
  induction plan generalizing calls with
  | done | unsupported => cases seen
  | one _ _ ih => cases seen; apply ih; assumption
  | test _ _ ih => cases seen; apply ih; assumption

def Unwind.append (plan rest : Unwind) : Unwind :=
  match plan with
  | .done => rest
  | .unsupported why => .unsupported why
  | .one duty tail => .one duty (tail.append rest)
  | .test t k => .test t fun b => (k b).append rest

def Unwind.sequence (parts : List Unwind) := parts.foldr append .done

theorem Unwind.active_append (env : Tape) (left right : Unwind) :
    (left.append right).active env =
      ((left.active env).bind fun before => (right.active env).map (before ++ ·)) := by
  induction left with
  | done => simp [append,active]
  | unsupported => rfl
  | one d t ih =>
    cases hit : t.active env <;> cases later : right.active env <;> simp [append,active,ih,hit,later]
  | test cond k ih =>
    cases hit : cond.value env <;> simp [append,active,hit,ih]

/-- The selected obligations of each component occur consecutively,
in precisely the order in which the components are disposed. -/
theorem Unwind.active_sequence (env : Tape) (parts : List Unwind) :
    (sequence parts).active env = (parts.mapM (active env)).map List.flatten := by
  induction parts with
  | nil => rfl
  | cons t ts ih =>
    change (t.append (sequence ts)).active env = _
    rw [active_append,ih,List.mapM_cons]
    cases t.active env <;> cases ts.mapM (active env) <;> rfl

abbrev Disposal := Atom → Unwind

def physical (types : Surface.TypeEnv) (ty : Surface.Ty) := (Surface.Ownership.coreType? types ty).isSome

/-- Field offsets are measured in physical places. A nested owning
type occupies one place. Copyable fields use their declared width. -/
def locations (types : Surface.TypeEnv) (base : Nat) (fields : List Surface.Ty) : List (Nat × Surface.Ty) :=
  match fields with
  | [] => []
  | field :: rest =>
    let width := if physical types field then 1 else types.width field
    (base,field) :: locations types (base+width) rest

def ordinal (types : Surface.TypeEnv) (records : List Record) (ty : Surface.Ty) (tag : String) : Result Nat := do
  let some name := Surface.Ownership.coreType? types ty | throw s!"missing owning layout '{ty.spelling}'"
  let some record := records.find? (·.name == name) | throw s!"missing stored carrier '{name}'"
  let some index := record.cases.findIdx? (·.1 == tag) | throw s!"missing case '{tag}'"
  return index

private def blocked (why : String) : Disposal := fun _ => .unsupported why

private def disposeFields (types : Surface.TypeEnv) (child : Surface.Ty → Disposal)
    (base : Nat) (fields : List Surface.Ty) : Disposal :=
  let plan := ((locations types base fields).filter fun (_,ty) => physical types ty).map fun (i,ty) => (i,child ty)
  fun owner => Unwind.sequence (plan.reverse.map fun (i,f) => f (owner.member i))

private def assemble (c : Expression.Source) (records : List Record) (remaining : Nat) (ty : Surface.Ty) : Disposal :=
  if c.types.isResource ty then
    match finalizer c ty.spelling with
    | .ok finish => fun owner => .one ⟨owner,finish,.keep⟩ .done
    | .error why => blocked why
  else match remaining with
    | 0 => blocked "recursive owning layout"
    | n+1 =>
      let fields := disposeFields c.types (assemble c records n)
      if c.types.isRecord ty then fields 0 ((c.types.fields ty).toList.map Prod.snd)
      else
        let arms := (c.types.alternatives ty).toList.map fun (name,payload) =>
          (ordinal c.types records ty name,fields 1 payload.toList)
        fun owner =>
          arms.foldr (fun (tag,dispose) tail =>
            match tag with
            | .error why => .unsupported why
            | .ok i => .test (Test.tag owner i) (fun yes => if yes then dispose owner else tail))
            (.unsupported "unknown owning alternative")

def disposal (c : Expression.Source) (records : List Record) :=
  assemble c records (c.types.ownerTypes.size + c.types.records.size + c.types.sums.size + c.types.privateCarriers.size + 1)

end Vive.Compiler.Correspondence.Marked
