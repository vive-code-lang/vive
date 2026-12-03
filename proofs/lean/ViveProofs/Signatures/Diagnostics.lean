-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Selection

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- The query reports a declaration-level issue at the containing module. -/
def Located (path code err : String) : Prop :=
  ∃ text, (failAt path (Site.atPosition 1 1) code text : Except String Unit) = .error err

private theorem loc {action : Except String α} (h : action = .error e)
    (display : ∃ text, action = failAt path (Site.atPosition 1 1) code text) : Located path code e := by
  obtain ⟨txt,show_⟩ := display
  rw [show_] at h
  exact ⟨txt,congrArg Except.error (Except.error.inj h)⟩

def Issue (m : Interface) (q : Option String) (err : String) : Prop :=
  (PhysicalOnly m q ∧ Located m.path "S_UNSUPPORTED" err) ∨ (Hidden m q ∧ Located m.path "S_VISIBILITY" err)

private theorem fold_error {step : β → α → Except String β} {xs : List α}
    (h : xs.foldlM step start = .error e) : ∃ prior x, x ∈ xs ∧ step prior x = .error e := by
  induction xs generalizing start with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldlM_cons] at h
    cases first : step start a with
    | error msg =>
      rw [first] at h
      cases h
      exact ⟨_,a,List.mem_cons_self,first⟩
    | ok v =>
      rw [first] at h
      obtain ⟨prior,x,mem,err⟩ := ih h
      exact ⟨prior,x,List.mem_cons_of_mem _ mem,err⟩

private theorem collect_error {f : α → Except String (Option β)} {xs : List α}
    (h : xs.foldlM (collect f) start = .error e) : ∃ x ∈ xs, f x = .error e := by
  obtain ⟨_,x,mem,pass⟩ := fold_error h
  refine ⟨x,mem,?_⟩
  unfold collect at pass
  cases g : f x with
  | error err => rw [g] at pass; cases pass; rfl
  | ok val => rw [g] at pass; cases val <;> contradiction

private theorem unsupported (pass : checkCore m entry = .error e) : Issue m entry e := by
  cases entry with
  | none => contradiction
  | some n =>
    obtain ⟨_,⟨k,symbol⟩,mem,fail⟩ := fold_error pass
    change checkPhysical m n k = .error e at fail
    by_cases hit : n = qualified m k ∧ Physical m k
    · obtain ⟨rfl,physical_⟩ := hit
      exact .inl ⟨⟨_,_,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,physical_,rfl⟩,
        loc fail (physical physical_)⟩
    · rw [checkPhysical_iff.mpr hit] at fail
      contradiction

private theorem visibility (pass : m.members.toList.foldlM (collect (member m entry)) before = .error e) :
    Issue m entry e := by
  obtain ⟨⟨k,f⟩,mem,fail⟩ := collect_error pass
  change memberInfo? m entry k f = .error e at fail
  have priv : ¬ Public m k f := by
    intro pub
    rw [member_iff.mpr ⟨pub,rfl⟩] at fail
    contradiction
  by_cases own : entry = some (qualified m k)
  · subst entry
    exact .inr ⟨⟨_,_,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,priv,rfl⟩,loc fail (hidden priv)⟩
  · rw [skipped_iff.mpr ⟨priv,own⟩] at fail
    contradiction

private theorem append_error (known : Coherent m) (pass : appendSignatures pkg entry prior m = .error e) :
    m.package = pkg ∧ Issue m entry e := by
  by_cases diff : m.package ≠ pkg
  · rw [outside diff] at pass
    contradiction
  have same : m.package = pkg := by simpa using diff
  refine ⟨same,?_⟩
  rw [append_eq same] at pass
  cases check : checkCore m entry with
  | error msg =>
    rw [check] at pass
    cases pass
    exact unsupported check
  | ok _ =>
    rw [check] at pass
    cases mem : m.members.toList.foldlM (collect (member m entry)) prior with
    | error msg =>
      rw [mem] at pass
      cases pass
      exact visibility mem
    | ok rows =>
      rw [mem] at pass
      change m.schemes.toList.foldlM (collect (numeric m)) rows = .error e at pass
      obtain ⟨⟨k,s⟩,hit,fail⟩ := collect_error pass
      obtain ⟨_,valid⟩ := known.numeric (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit)
      unfold numeric at fail
      rw [valid] at fail
      contradiction

theorem denied (snap : Snapshot logical ms) (bad : ¬ Allowed pkg entry ms) :
    ∃ m ∈ ms, ∃ err, m.package = pkg ∧ callableSignatures pkg logical entry = .error err ∧ Issue m entry err := by
  cases rows : ms.foldlM (appendSignatures pkg entry) #[] with
  | ok rs => exact (bad ((allowed_iff snap.coherent).mpr ⟨_,gather_iff.mp rows⟩)).elim
  | error err =>
    obtain ⟨prior,m,member,fail⟩ := fold_error rows
    obtain ⟨root,issue⟩ := append_error (snap.coherent m member) fail
    refine ⟨m,member,err,root,?_,issue⟩
    unfold callableSignatures
    rw [modules_iff.mpr snap]
    change (ms.foldlM (appendSignatures pkg entry) #[] >>= signatureReport pkg entry) = .error err
    rw [rows]
    rfl

private theorem qualified_dot (m : Interface) (k : String) : '.' ∈ (qualified m k).toList := by
  simp [qualified]

theorem unqualified {n : String} (snap : Snapshot logical ms) (plain : '.' ∉ n.toList) :
    ∃ text, callableSignatures pkg logical (some n) = failAt pkg (Site.atPosition 1 1) "S_SIGNATURE" text := by
  have ne (m : Interface) (k : String) : n ≠ qualified m k := by
    intro eq
    exact plain (eq ▸ qualified_dot m k)
  apply unknown snap
  · intro m _ _
    constructor
    · rintro ⟨_,_,_,_,eq⟩; exact ne _ _ (Option.some.inj eq)
    · rintro ⟨_,_,_,_,eq⟩; exact ne _ _ (Option.some.inj eq)
  · intro ok
    obtain ⟨i,⟨m,member,_,pub⟩,eq⟩ := ok _ rfl
    obtain ⟨_,name,_⟩ := pub.named (snap.coherent m member)
    exact ne _ _ (eq.symm.trans name)

end ViveProofs.Signatures
