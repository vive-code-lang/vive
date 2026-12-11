-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Reference.FrameOccupancy.Composition.Sites
import Vive.Core.Reference.FrameOccupancy.Arena.Transition

/-! Destination transfer needs a memory store across calls. Keep the
    ordinary frame certificate free of assumptions about such stores. -/
namespace Vive.Core.Reference.Ownership.Arena
open FrameOccupancy.Composition

abbrev Dest (rs : List Record) (d : Proc) (before yes no : Facts) (op : Operation) :=
  Signature rs d before (element d op) op ∧
    Refines (effects before (element d op) op).yes yes ∧
    ∀ e ∈ (effects before (element d op) op).no, Refines e no

def Rule (p : Checked) (names : List String) (d : Proc) (facts : Nat → Facts) (pc : Nat) (ins : Instr) : Prop :=
  match ins with
  | .step (.destination op) yes no => Dest p.records d (facts pc) (facts yes) (facts no) op
  | _ => At p names d facts pc ins ∧ safeAt p.records d (facts pc) ins

private def verify (p : Checked) (names : List String) (d : Proc) (fs : Nat → Facts) (pc : Nat)
    (ins : Instr) : Result (PLift (Rule p names d fs pc ins)) := do
  if known : (ins matches .step (.destination _) ..) then
    match ins with
    | .step (.destination op) y n =>
      if correct : Dest p.records d (fs pc) (fs y) (fs n) op then return ⟨correct⟩
      throw s!"{d.name}:{pc}: incompatible destination, ticket or payload transfer"
    | _ => throw "expected destination instruction"
  else
    let checked ← checkAt p names d fs pc ins
    if safe : safeAt p.records d (fs pc) ins then
      return ⟨by unfold Rule; split <;> first | contradiction | exact ⟨checked.down,safe⟩⟩
    throw s!"{d.name}:{pc}: unproved ownership transfer"

abbrev Body (source : Program) (p : Checked) (names : List String) (q : CheckedProc) (rows : Rows) :=
  CertifiedRows source p q rows fun facts pc ins =>
    Rule p names q.decl facts pc ins ∧ dispatchable p names q (facts pc) pc ins

private def validate (source : Program) (p : Checked) (names : List String) (q : CheckedProc)
    (plan : FlowPlan p) : Result (PLift (∃ rows, Body source p names q rows)) :=
  let checked : Certification.Result (PLift (∃ rows, Body source p names q rows)) :=
    plan.inspect source q s!"{q.decl.name}: unproved entry frame" fun facts pc ins => do
      let step ← verify p names q.decl facts pc ins
      if arms : dispatchable p names q (facts pc) pc ins then return ⟨step.down,arms⟩
      throw "unproved parallel captures"
  checked.mapError fun e => e.pc.elim e.reason fun pc => s!"{e.procedure}:{pc}: {e.reason}"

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
      let plan := FlowPlan.infer p
      let all ← Certification.all (P := fun q : CheckedProc => q.decl.nativeLeaf.isNone → ∃ rows, Body source p names q rows)
        (fun q => do
          if h : q.decl.nativeLeaf.isNone then
            let body ← validate source p names q plan
            return ⟨fun _ => body.down⟩
          else return ⟨fun bad => (h bad).elim⟩) p.procs
      return ⟨root,found,local_,names,by
        rw [Checked.findProc?_eq] at found
        exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩,
        fun _ _ q hit => all.down q (by rw [Checked.findProc?_eq] at hit; exact List.mem_of_find?_eq_some hit)⟩
    throw s!"'{entry}' has no local body"

end Vive.Core.Reference.Ownership.Arena
