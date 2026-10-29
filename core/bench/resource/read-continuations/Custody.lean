import Vive.Values.Syntax
import Vive.Values.Check
import Vive.Values.ScalarForwarding

open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine

namespace Vive.ReadContinuations

/-- A real call in the checked graph that leaves a particular caller slot
    outside its argument list. No assumption about the slot's value is needed. -/
structure Retained (caller : CheckedProc) (name : String) where
  pc : Nat
  slot : Nat
  args : List Nat
  params : List Ty
  yes : Nat
  no : Nat
  call : caller.code[pc]? = some (.step (.call name params args []) yes no)
  separate : slot ∉ args

private def Retained.continuation (site : Retained caller name) (before : Slots)
    (parents : List (Nat × ByteView)) : Continuation :=
  ⟨⟨caller,site.pc,moveArgs before site.args⟩,site.args,parents,site.yes,site.no⟩

/-- Entry installs the ordinary call continuation with the original inputs.
    This is the real reference-machine transition. -/
theorem Retained.enter (site : Retained caller name) (before values : Slots)
    (prepared : prepareCall before site.args [] = .ok (some (values,parents)))
    (found : findProc p name = .ok callee) (localBody : callee.decl.foreignSymbol.isSome = false) :
    advance p policy ⟨caller,site.pc,before⟩ stack mem =
      .ok (.next (frame callee values) (site.continuation before parents :: stack) mem) := by
  simp [advance,site.call,prepared,found,localBody,Retained.continuation,bind,Except.bind,pure,Except.pure]

/-- On either ordinary return the chosen edge receives the identical unpassed
    slot, even if the callee changed every argument and all external memory. -/
theorem Retained.resume (site : Retained caller name) (before : Slots) (returned : Frame)
    (ordinary : returned.proc.code[returned.pc]? = some (.ret ok)) :
    ∃ next, advance p policy returned (site.continuation before parents :: stack) mem =
        .ok (.next next stack mem) ∧ next.pc = (if ok then site.yes else site.no) ∧
      next.slots[site.slot]? = before[site.slot]? := by
  let slots := restoreArgs (moveArgs before site.args) site.args (restoreParents parents returned.slots)
  refine ⟨⟨caller,if ok then site.yes else site.no,slots⟩,?_,rfl,?_⟩
  · simp [advance,ordinary,Retained.continuation,slots,bind,Except.bind,pure,Except.pure]
  · apply ScalarInputs.restoreArgs_preserves_slot
    intro j member
    exact (site.separate (List.mem_iff_getElem?.mpr ⟨j,List.mem_zipIdx_iff_getElem?.mp member⟩)).elim

def retainedAt (caller : CheckedProc) (name localName : String) : Result (Retained caller name) := do
  let some slot := caller.decl.slots.findIdx? (·.name == localName) | throw s!"unknown slot {localName}"
  for pc in [:caller.code.size] do
    match h : caller.code[pc]? with
    | some (.step (.call target params args []) yes no) =>
      if matchesName : target = name then
        if separate : slot ∉ args then
          return ⟨pc,slot,args,params,yes,no,by simpa [matchesName] using h,separate⟩
        else throw s!"the call passes {localName}"
    | _ => pure ()
  throw s!"no direct call to {name}"

end Vive.ReadContinuations

#print axioms Vive.ReadContinuations.Retained.enter
#print axioms Vive.ReadContinuations.Retained.resume

def main : List String → IO Unit
  | [source] => do
    let checked ← IO.ofExcept (check (← readProgram source))
    let client ← IO.ofExcept (findProc checked "finish_read")
    for (call,retained) in [("target_first","ack"),("late_ack","data"),("recycle","data")] do
      let site ← IO.ofExcept (Vive.ReadContinuations.retainedAt client call retained)
      IO.println s!"{call}\tpc={site.pc}\t{retained}=slot{site.slot}\tsuccess={site.yes}\trefusal={site.no}"
  | _ => throw (IO.userError "expected the Core entry source")
