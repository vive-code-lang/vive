import Vive.Compiler.Load
import Vive.Frontend
import Vive.Core.Check
import Vive.Core.Range.Restoration
import Vive.Core.Reference.InstructionStep

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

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
  Frame.save ⟨caller,site.pc,before⟩ site.args parents site.yes site.no

/-- Entry installs the ordinary call continuation with the original inputs.
    This is the real reference-machine transition. -/
theorem Retained.enter (site : Retained caller name) (before values : Slots)
    (prepared : prepareCall before site.args [] = .ok (some (values,parents)))
    (found : findProc p name = .ok callee) (localBody : callee.decl.nativeLeaf.isSome = false) :
    advance p policy ⟨caller,site.pc,before⟩ stack mem =
      .ok (.next (frame callee values) (site.continuation before parents :: stack) mem) := by
  exact advance_call site.call prepared found localBody

/-- On either ordinary return the chosen edge receives the identical unpassed
    slot, even if the callee changed every argument and all external memory. -/
theorem Retained.resume (site : Retained caller name) (before : Slots) (returned : Frame)
    (ordinary : returned.proc.code[returned.pc]? = some (.ret ok)) :
    ∃ next, advance p policy returned (site.continuation before parents :: stack) mem =
        .ok (.next next stack mem) ∧ next.pc = (if ok then site.yes else site.no) ∧
      next.slots[site.slot]? = before[site.slot]? := by
  refine ⟨(site.continuation before parents).resume ok returned.slots,?_,rfl,?_⟩
  · simp [advance,ordinary,pure,Except.pure]
  · simp only [Continuation.resume, Retained.continuation, Frame.save, Range.restore_moved]
    exact Range.restore_unpassed _ _ _ _ site.separate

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
    let path ← IO.FS.realPath source
    let files ← Vive.Source.load path
    let checked ← Vive.Compiler.checkFiles files
    let client ← IO.ofExcept (findProc checked ((files.names.getD path.toString {}).symbol "finish_read"))
    let names := files.names.getD client.decl.origin {}
    for (call,retained) in [("target_first","ack"),("late_ack","data"),("recycle","data")] do
      let site ← IO.ofExcept (Vive.ReadContinuations.retainedAt client (names.symbol call) retained)
      IO.println s!"{call}\tpc={site.pc}\t{retained}=slot{site.slot}\tsuccess={site.yes}\trefusal={site.no}"
  | _ => throw (IO.userError "expected the Core entry source")
