-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Core.Reference.FrameOccupancy.Arena.Transition

/-! Destination transfer needs a memory store across calls. Keep the
    ordinary frame certificate free of assumptions about such stores. -/
namespace Vive.Core.Reference.Ownership.Arena
open FrameOccupancy.Composition

abbrev Dest (rs : List Record) (d : Proc) (before yes no : Facts) (op : Operation) :=
  Signature rs d before (element d op) op ∧
    Refines (effects before (element d op) op).yes yes ∧
    ∀ e ∈ (effects before (element d op) op).no, Refines e no

def Rule (p : Checked) (names : List String) (d : Proc) (rows : Rows) (pc : Nat) (ins : Instr) : Prop :=
  let facts := factsAt p.records d rows
  match ins with
  | .step (.destination op) yes no => Dest p.records d (facts pc) (facts yes) (facts no) op
  | _ => At p names d facts pc ins ∧ safeAt p.records d (facts pc) ins

private def verify (p : Checked) (names : List String) (d : Proc) (rows : Rows) (pc : Nat)
    (ins : Instr) : Result (PLift (Rule p names d rows pc ins)) := do
  let fs := factsAt p.records d rows
  if known : (ins matches .step (.destination _) ..) then
    match ins with
    | .step (.destination op) y n =>
      if correct : Dest p.records d (fs pc) (fs y) (fs n) op then return ⟨correct⟩
      throw s!"{d.name}:{pc}: incompatible destination, ticket or payload transfer"
    | _ => throw "expected destination instruction"
  else
    let checked ← checkAt p names d fs pc ins
    if safe : safeAt p.records d (fs pc) ins then
      return ⟨by unfold Rule; dsimp only; split <;> first | contradiction | exact ⟨checked.down,safe⟩⟩
    throw s!"{d.name}:{pc}: unproved ownership transfer"

structure Body (source : Program) (p : Checked) (names : List String) (q : CheckedProc) (rows : Rows) : Prop where
  flow : Check.flowStates source q.decl q.code p.withoutErr (CallFrame.infer p) = .ok rows
  declared : Check.checkSlotDeclarations source q.decl = .ok ()
  start : ∃ first, q.decl.slots.toArray.mapM (Check.entrySlot q.decl) = .ok first ∧
    Refines (initial p.records q.decl first) (factsAt p.records q.decl rows 0)
  site : ∀ pc ins, q.code[pc]? = some ins → (state rows pc).size = (state rows 0).size →
    Rule p names q.decl rows pc ins ∧ dispatchable p names q (factsAt p.records q.decl rows pc) pc ins

def each {P : α → Prop} (inspect : (x : α) → Result (PLift (P x))) :
    (xs : List α) → Result (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let head ← inspect x
    let tail ← each inspect xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

private def validate (source : Program) (p : Checked) (names : List String) (q : CheckedProc)
    (total : Std.HashSet String) (valid : total = p.withoutErr)
    (plan : CallFrame.Plan) (checked : plan = CallFrame.infer p) : Result (PLift (∃ rows, Body source p names q rows)) := do
  match declared : Check.checkSlotDeclarations source q.decl with
  | .error e => throw e
  | .ok () =>
  match flow : Check.flowStates source q.decl q.code total plan with
  | .error e => throw e
  | .ok rows =>
  match init : q.decl.slots.toArray.mapM (Check.entrySlot q.decl) with
  | .error e => throw e
  | .ok first =>
  if start : Refines (initial p.records q.decl first) (factsAt p.records q.decl rows 0) then
    let ready ← each (P := fun i : Fin q.code.size => (state rows i).size = (state rows 0).size →
        Rule p names q.decl rows i q.code[i] ∧
        dispatchable p names q (factsAt p.records q.decl rows i) i q.code[i]) (fun i => do
      if h : (state rows i).size = (state rows 0).size then
        let ok ← (verify p names q.decl rows i q.code[i]).mapError fun why => s!"{q.decl.name}:{i.val}: {why}"
        if arms : dispatchable p names q (factsAt p.records q.decl rows i) i q.code[i] then
          return ⟨fun _ => ⟨ok.down,arms⟩⟩
        throw s!"{q.decl.name}:{i.val}: unproved parallel captures"
      else return ⟨fun bad => (h bad).elim⟩) (List.finRange q.code.size)
    return ⟨⟨rows,checked ▸ valid ▸ flow,declared,⟨first,init,start⟩,by
      intro pc _ hit
      obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
      exact ready.down ⟨pc,bound⟩ (List.mem_ofFn.mpr ⟨_,rfl⟩)⟩⟩
  throw s!"{q.decl.name}: unproved entry frame"

structure Certificate (source : Program) (p : Checked) (entry : String) where
  root : CheckedProc
  resolved : p.findProc? entry = some root
  local_ : root.decl.nativeLeaf.isNone
  names : List String
  included : entry ∈ names
  bodies : ∀ n ∈ names, ∀ q, p.findProc? n = some q → q.decl.nativeLeaf.isNone → ∃ rows, Body source p names q rows

def certify (source : Program) (p : Checked) (entry : String) : Result (Certificate source p entry) := do
  let names := p.procs.map (·.decl.name)
  match found : p.findProc? entry with
  | none => throw s!"unknown entry '{entry}'"
  | some root =>
    if local_ : root.decl.nativeLeaf.isNone then
      let total := p.withoutErr
      let plan := CallFrame.infer p
      let all ← each (P := fun q : CheckedProc => q.decl.nativeLeaf.isNone → ∃ rows, Body source p names q rows)
        (fun q => do
          if h : q.decl.nativeLeaf.isNone then
            let body ← validate source p names q total rfl plan rfl
            return ⟨fun _ => body.down⟩
          else return ⟨fun bad => (h bad).elim⟩) p.procs
      return ⟨root,found,local_,names,by
        rw [Checked.findProc?_eq] at found
        exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩,
        fun _ _ q hit => all.down q (by rw [Checked.findProc?_eq] at hit; exact List.mem_of_find?_eq_some hit)⟩
    throw s!"'{entry}' has no local body"

end Vive.Core.Reference.Ownership.Arena
