-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Rules
import Vive.Certification
import Vive.Certification.Traversal
import Vive.Analysis.Reachable

/-! Read a certificate for one entry and its reachable callees. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

open Rules

private def returns (proc : CheckedProc) (ok : Bool) :=
  proc.decl.nativeLeaf.isSome || proc.code.any fun | .ret b => b == ok | _ => false

private theorem can_return (hit : .ret ok ∈ proc.code ∨ proc.decl.nativeLeaf.isSome) : returns proc ok = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases hit with returned | foreign
  · exact .inr (Array.any_eq_true'.mpr ⟨_,returned,by simp⟩)
  · exact .inl foreign

private def checkStep (program : Checked) (names : List String) (d : Proc) (a yes no : Facts)
    (op : Op) : Result (PLift (Step program names d a yes no op)) := do
  match op with
  | .call name _ xs ws =>
    if member : name ∈ names then
      match found : program.findProc? name with
      | none => throw s!"unknown callee '{name}'"
      | some callee =>
        if fits : Fits program.records callee.decl (gather a xs) then
          if preflight : ws.isEmpty = false → Refines a no then
            if windows : Windowed program.records callee.decl ws (gather a xs) then
              if restored : ∀ ok : Bool, returns callee ok = true →
                  Refines (resume a xs (outputs program.records callee.decl ok)) (if ok then yes else no) then
                if aliases : Aliases program.records callee.decl a xs then
                  return ⟨.call member found fits preflight windows aliases (fun ok hit => restored ok (can_return hit))⟩
                throw "repeated argument may carry an owner"
              throw s!"return from '{name}' does not establish the caller's frame"
            throw s!"window passed to '{name}' lacks a retained descriptor"
          throw s!"window refusal before '{name}' does not establish the caller's frame"
        throw s!"arguments to '{name}' have unproved occupancy, byte descriptor or product shape"
    throw s!"callee '{name}' is outside the inspected graph"
  | other =>
    match computed : primitive program.records d a other with
    | none => throw "unsupported primitive"
    | some edges =>
      if good : Refines edges.yes yes then
        if bad : ∀ b ∈ edges.no, Refines b no then return ⟨.op computed good bad⟩
        throw "refusal does not establish the successor frame"
      throw "success does not establish the successor frame"

def checkAt (program : Checked) (names : List String) (d : Proc)
    (facts : Nat → Facts) (pc : Nat) (instr : Instr) :
    Result (PLift (At program names d facts pc instr)) := do
  match instr with
  | .step op yes no => checkStep program names d (facts pc) (facts yes) (facts no) op
  | .ret ok =>
    if valid : Refines (facts pc) (outputs program.records d ok) then return ⟨valid⟩
    throw "return does not establish the declared occupancy or reference origin"
  | .jump dst =>
    if valid : Refines (facts pc) (facts dst) then return ⟨valid⟩
    throw "jump does not establish the successor frame"
  | .fault => return ⟨True.intro⟩

private def checkBody (source : Program) (program : Checked) (total : Std.HashSet String)
    (admitted : total = program.withoutErr) (plan : CallFrame.Plan)
    (frame : plan = CallFrame.infer program) (names : List String) (name : String) :
    Certification.Result (PLift (Covered source program names name)) := do
  let fail := Certification.Failure.mk name none
  match found : program.findProc? name with
  | none => throw (fail "missing procedure")
  | some proc =>
    if proc.decl.nativeLeaf.isSome || proc.decl.isMethod || (program.methods.lookup name).isSome then
      throw (fail "foreign or dispatched body")
    match declared : Check.checkSlotDeclarations source proc.decl with
    | .error e => throw (fail e)
    | .ok () =>
    match flow : Check.flowStates source proc.decl proc.code total plan with
    | .error e => throw (fail e)
    | .ok rows =>
    match init : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) with
    | .error e => throw (fail e)
    | .ok first =>
    let facts := factsAt program.records proc.decl rows
    let vacancies := VacantSuffix.analyze proc.code plan
    if start : Refines (initial program.records proc.decl first) (facts 0) then
      let sites ← Certification.indices
        (P := fun pc : Fin proc.code.size => (state rows pc).size = (state rows 0).size →
          At program names proc.decl facts pc (edge vacancies pc proc.code[pc]) ∧ dispatchable program names proc (facts pc) pc proc.code[pc] ∧
            Ownership.safeAt program.records proc.decl (facts pc) proc.code[pc])
        fun pc => do
          if reachable : (state rows pc).size = (state rows 0).size then
            let site ← (checkAt program names proc.decl facts pc (edge vacancies pc proc.code[pc])).mapError (Certification.Failure.mk name (some pc))
            if arms : dispatchable program names proc (facts pc) pc proc.code[pc] then
              if safe : Ownership.safeAt program.records proc.decl (facts pc) proc.code[pc] then
                return ⟨fun _ => ⟨site.down,arms,safe⟩⟩
              throw (Certification.Failure.mk name (some pc) "unsupported ownership transfer")
            throw (Certification.Failure.mk name (some pc) "joined inputs do not match the worker frames")
          else return ⟨fun same => (reachable same).elim⟩
      return ⟨⟨proc,rows,found,frame ▸ admitted ▸ flow,declared,⟨first,init,start⟩,by
        intro pc instr atPC
        obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp atPC
        rw [← frame]
        exact sites.down ⟨pc,inside⟩⟩⟩
    throw (fail "entry requires an origin beyond argument occupancy")

/-- Direct call targets, including the calls named by a dispatch site. -/
def callees (program : Checked) (name : String) : Result (List String) := do
  let proc ← Machine.findProc program name
  return proc.code.toList.filterMap fun | .step (.call n ..) .. => some n | _ => none

/-- Only the called bodies need to be in the fragment. Resolve direct calls
    as the Reference machine does, leaving other exports unexamined. -/
def certify (source : Program) (program : Checked) (name : String) (hosted : Bool := false) :
    Certification.Result (Certificate source program name hosted) := do
  match walk : Analysis.Reachable.reachableFromRoots [name] (callees program) with
  | .error e => throw ⟨name,none,e⟩
  | .ok names =>
    let total := program.withoutErr
    let plan := CallFrame.infer program
    let all ← Certification.all (xs := names) (P := fun child => Covered source program names child ∨
        (hosted = true ∧ child ≠ name ∧ Supplied program child = true)) fun child => do
      if leaf : hosted = true ∧ child ≠ name ∧ Supplied program child = true then return ⟨.inr leaf⟩
      let body ← checkBody source program total rfl plan rfl names child
      return ⟨.inl body.down⟩
    have included := (Analysis.Reachable.reachableFromRoots_exact walk).2.1 name
    return ⟨names,included.mpr (.root (by simp)),all.down⟩

def certifySupplied (source : Program) (program : Checked) (name : String) :=
  certify source program name true

end Vive.Core.Reference.FrameOccupancy.Composition
