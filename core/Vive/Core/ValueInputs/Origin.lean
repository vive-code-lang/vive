-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs

/-! Header facts shared by input admission, concrete rechecking and
    publication. Successful expansion preserves the source formals. -/
namespace Vive.Core
open Result

namespace StagedResults

inductive Origin (d : Proc) : Proc → Prop where
  | unchanged : Origin d d
  | staged {relocate : Nat → Nat} (results : List Slot) (members : results ⊆ d.args)
      (checked : d.nativeLeaf = none) (ordinary : d.isMethod = false) :
      Origin d {d with
        body, labels := d.labels.map fun (name,pc) => (name,relocate pc)
        stagedResults := results.map (·.name)
        locals := d.locals ++ results.map fun s => {s with name := workingSlot s.name}}

theorem origin (run : expand d = .ok q) : Origin d q := by
  simp only [expand,pure_bind] at run
  split at run <;> try {cases run; exact .unchanged}
  split at run <;> try {cases run; exact .unchanged}
  split at run <;> try contradiction
  rename_i allowed
  have local_ : d.nativeLeaf = none ∧ d.isMethod = false := by simpa using allowed
  split at run <;> try contradiction
  split at run <;> try contradiction
  obtain ⟨state,_,run⟩ := bind_ok run
  cases run
  let shift := fun (pc : Nat) => state.2[pc]?.getD (state.1.size + (pc - d.body.size))
  exact .staged (relocate := shift) _ (fun _ mem => (List.mem_filter.mp mem).1) local_.1 local_.2

end StagedResults

namespace ValueInputs

def localCopy (s : Slot) : Slot := {s with name := s!"(value copy {s.name})", live := false}

def entryCopy (d : Proc) (name : String) : Line :=
  {location := d.location, content := ["dup",name,s!"(value input {name})"]}

def CopySource (d : Proc) (s : Slot) : Prop :=
  d.args.find? (·.name == s.name) = some s ∧ s.live

theorem CopySource.member (h : CopySource d s) : s ∈ d.args := List.mem_of_find?_eq_some h.1

/-- The first formal matching each requested name is live.
    Private slots and entry copies follow the requested order. Back edges
    skip the copies and both exits retain the original inputs. -/
theorem copy_origin (done : copyInputs d names = .ok out) :
    ∃ sources : List Slot, sources.map (·.name) = names ∧ (∀ s ∈ sources, CopySource d s) ∧
      out = {d with
        locals := d.locals ++ sources.map localCopy
        body := (names.map (entryCopy d)).toArray ++ d.body
        labels := d.labels.map fun (label,pc) => (label, pc + names.length)
        yes := d.yes ++ names.filter (!d.yes.contains ·)
        no := d.no ++ names.filter (!d.no.contains ·)} := by
  obtain ⟨⟨copies,initial⟩,run,finish⟩ := bind_ok done
  let adds := fun (st : MProd (Array Slot) (Array Line)) (ns : List String) =>
    ∃ args : List Slot, args.map (·.name) = ns ∧ (∀ s ∈ args, CopySource d s) ∧
      copies.toList = st.1.toList ++ args.map localCopy ∧
      initial.toList = st.2.toList ++ ns.map (entryCopy d)
  have trace : adds ⟨#[],#[]⟩ names := by
    clear done finish
    generalize (MProd.mk (#[] : Array Slot) (#[] : Array Line)) = state at *
    induction names generalizing state with
    | nil =>
      cases run
      exact ⟨[],by simp,by simp,by simp,by simp⟩
    | cons name ns ih =>
      rw [List.forIn_cons] at run
      obtain ⟨_,step,rest⟩ := bind_ok run
      split at step <;> try contradiction
      rename_i arg found
      split at step <;> try contradiction
      rename_i ready
      cases step
      have hit := List.find?_some found
      have key : arg.name = name := eq_of_beq hit
      subst name
      obtain ⟨args,order,live,slots,rows⟩ := ih _ rest
      refine ⟨arg::args,by simp [order],List.forall_mem_cons.mpr ⟨⟨found,ready⟩,live⟩,?_,?_⟩
      · simpa [localCopy] using slots
      · simpa [entryCopy] using rows
  obtain ⟨args,order,live,slots,rows⟩ := trace
  have body : initial = (names.map (entryCopy d)).toArray := by
    apply Array.toList_inj.mp; simpa using rows
  refine ⟨args,order,live,?_⟩
  cases finish
  simp only [slots,body,List.size_toArray,List.length_map]
  rfl

/-- Fresh input expansion runs after staging. An empty binding list
    leaves the staged frame intact. Otherwise the body receives copies. -/
theorem expansion (run : expand d = .ok q) :
    ∃ s, StagedResults.expand d = .ok s ∧
      (s.valueInputs = [] ∧ q = s ∨ s.nativeLeaf = none ∧ copyInputs s s.valueInputs = .ok q) := by
  obtain ⟨s,stage,run⟩ := bind_ok run
  refine ⟨s,stage,?_⟩
  simp only [pure_bind] at run
  split at run
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),(Except.ok.inj run).symm⟩
  split at run <;> try contradiction
  rename_i leaf
  split at run <;> try contradiction
  exact .inr ⟨by simpa using leaf,run⟩

/-- Changes confined to the body, its locals, output staging and exits. -/
def Preserved (d q : Proc) := q = {d with
  body := q.body, labels := q.labels, locals := q.locals,
  stagedResults := q.stagedResults, yes := q.yes, no := q.no}

private theorem staged (run : StagedResults.expand d = .ok q) : Preserved d q := by
  cases StagedResults.origin run <;> rfl

theorem expand_preserved (run : expand d = .ok q) : Preserved d q := by
  obtain ⟨s,stage,⟨_,rfl⟩|⟨_,copy⟩⟩ := expansion run
  · exact staged stage
  obtain ⟨_,_,_,rfl⟩ := copy_origin copy
  rw [staged stage]
  rfl

theorem recheck_preserved (run : recheck d = .ok q) : Preserved d q := by
  unfold recheck at run
  split at run
  · exact staged run
  · exact expand_preserved run

end ValueInputs
end Vive.Core
