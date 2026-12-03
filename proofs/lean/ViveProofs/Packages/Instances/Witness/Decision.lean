-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Witness.Complete
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.Names

/-! Agreement of the exclusion decision and its diagnostic under
    concrete method dispatch. -/
namespace ViveProofs.Packages.Instances.Witness
open Vive.Core

theorem Path.needed {root : ProcInstance} (route : Path p r policy root req names) (closed : Covers p [destination p root] pool) :
    Needed p [destination p root] (destination p req) := by
  induction route with
  | root => exact .root (by simp)
  | next _ _ _ used _ prev =>
    obtain ⟨j,sel⟩ := (closed.resolved _ (closed.needed prev)).2 _ used
    rw [selected sel]
    exact .call prev ⟨_,used,sel⟩

theorem Located.violation (hit : Located p r policy root d ps why)
    (issued : p.callRestrictions pool policy = .ok r) (closed : Covers p [destination p root] pool) :
    ∃ j, Needed p [destination p root] j ∧ Violation p.records p.procs policy j.name := by
  obtain ⟨_,_,q,path,read,_,_,issue,_⟩ := hit
  obtain ⟨member,name⟩ := findDecl?_member read
  refine ⟨_,path.needed closed,q,member,name,?_⟩
  simp [CallPolicy.local_iff (Checked.restrictions_graph issued).2.1 issue]

def Concrete (p : Checked) (root : ProcInstance) :=
  ∀ src, Needed p [root] src → ∀ req, Requested p src req → Ground req.types

private theorem arrived (path : Path p r policy root req ps) (body : p.findProc? (destination p req).name = some q)
    (issue : q.violation? policy r.nativeTypes = .ok (some why)) : ∃ d names w, Located p r policy root d names w :=
  ⟨_,_,_,_,_,_,path,body,rfl,rfl,issue,CallPolicy.issue_at issue⟩

private theorem trace {p : Checked} (accepted : check program = .ok p)
    (issued : p.callRestrictions pool policy = .ok r) (closed : Covers p [destination p root] pool)
    (concrete : Concrete p (destination p root)) (bad : Denied p policy pool src)
    (path : Path p r policy root req ps) (here : destination p req = src) :
    ∃ d names why, Located p r policy root d names why := by
  have all := inspectable closed issued
  induction bad generalizing req ps with
  | violation member bad =>
    obtain ⟨q,issue,_,body,why,_⟩ := all _ member
    rw [← here] at body
    cases issue with
    | some => exact arrived path body why
    | none =>
      obtain ⟨source,mem,name,violates⟩ := bad
      have same := findDecl?_named (check_unique accepted) mem
      rw [name,←here] at same
      cases Option.some.inj (same.symm.trans body)
      exact (violates ((CallPolicy.local_iff (Checked.restrictions_graph issued).2.1 why).mpr rfl)).elim
  | caller member edge bad ih =>
    obtain ⟨q,issue,_,body,why,_⟩ := all _ member
    rw [← here] at body edge
    cases issue with
    | some => exact arrived path body why
    | none =>
      obtain ⟨child,used,sel⟩ := edge
      have ground := concrete _ (path.needed closed) _ used
      have denied : r.callEffect child.name child.types = .excluded := by
        rw [callEffect_selected (check_methodNames accepted) issued ground sel bad.member,if_pos]
        rw [contains_iff issued,if_pos bad.member]
        exact bad
      exact ih (.next path body why used denied) (selected sel)

theorem decision {p : Checked} (accepted : check program = .ok p)
    (chosen : p.instancesFrom roots = .ok pool) (issued : p.callRestrictions pool policy = .ok r)
    (sel : p.selectMethod root = .ok i) (member : i ∈ pool) (ground : Ground root.types) (concrete : Concrete p i) :
    (r.callEffect root.name root.types = .excluded ∧ ∃ d ps why, r.witness p policy root = .ok (some (d,ps,why)) ∧
      Located p r policy root d ps why) ∨ (r.callEffect root.name root.types = .safe ∧ r.witness p policy root = .ok none) := by
  have eq := selected sel
  have reached := ((instances_exact chosen).2 i).mp member
  have cover := covers chosen
  have closed : Covers p [destination p root] pool :=
    ⟨by simpa [eq],cover.resolved,cover.closed⟩
  rw [callEffect_selected (check_methodNames accepted) issued ground sel member]
  rcases exhaustive chosen issued sel member with ⟨d,ps,why,found,loc⟩ | ⟨missing,absent⟩
  · have issue := loc.violation issued closed
    rw [eq] at issue
    rw [if_pos ((contains_needed_iff chosen reached issued).mpr issue)]
    exact .inl ⟨rfl,d,ps,why,found,loc⟩
  have permit : ¬r.contains i.name i.types := by
    rw [contains_iff issued,if_pos member]
    intro bad
    obtain ⟨d,ps,why,loc⟩ := trace accepted issued closed (eq.symm ▸ concrete) bad .root eq
    exact absent d ps why loc
  rw [if_neg permit]
  exact .inr ⟨rfl,missing⟩

/-- The same conclusion for every supplied ground call at a selected
    site of the inventory actually built during checking. -/
theorem checked {p : Checked} (accepted : check program = .ok p)
    (discovered : p.methodInstances ordinary = .ok instances) (issued : p.callRestrictions instances policy = .ok r)
    (member : src ∈ instances) (use : Requested p src req) (ground : Concrete p src) :
    (r.callEffect req.name req.types = .excluded ∧ ∃ d ps why, r.witness p policy req = .ok (some (d,ps,why)) ∧
      Located p r policy req d ps why) ∨ (r.callEffect req.name req.types = .safe ∧ r.witness p policy req = .ok none) := by
  unfold Checked.methodInstances at discovered
  split at discovered
  · cases discovered; cases member
  simp only [pure_bind] at discovered
  have chosen := indexed_iff.mpr discovered
  have ready := covers chosen
  obtain ⟨i,sel⟩ := (ready.resolved src member).2 req use
  have edge : Edge p src i := ⟨req,use,sel⟩
  have self : Needed p [src] src := .root (by simp)
  exact decision accepted chosen issued sel (ready.closed src member i edge) (ground src self req use)
    (fun _ next => ground _ ((self.call edge).then_ next))

end ViveProofs.Packages.Instances.Witness
