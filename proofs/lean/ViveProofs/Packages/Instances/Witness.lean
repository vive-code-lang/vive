-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances
import Vive.Core.CallEffects.Policy

/-! The call-policy diagnostic names a finite path of selected
    declarations and the local policy issue which ended that path. -/
namespace ViveProofs.Packages.Instances.Witness
open Vive.Core

def destination (p : Checked) (req : ProcInstance) :=
  (p.methods.select req).toOption.getD req

/-- The path accumulates authored names. A next request comes from
    a feasible call site or a declared callback after substitution. -/
inductive Path (p : Checked) (r : CallRestrictions) (policy : CallPolicy) (root : ProcInstance) :
    ProcInstance → List String → Prop where
  | root : Path p r policy root root []
  | next (prev : Path p r policy root req names) (body : p.findProc? (destination p req).name = some q)
      (valid : q.violation? policy r.nativeTypes = .ok none) (used : Requested p (destination p req) child)
      (excluded : r.callEffect child.name child.types = .excluded) :
      Path p r policy root child (names ++ [q.decl.sourceName])

def Located (p : Checked) (r : CallRestrictions) (policy : CallPolicy) (root : ProcInstance)
    (decl : Proc) (names : List String) (issue : PolicyViolation) :=
  ∃ req prefix_ q, Path p r policy root req prefix_ ∧ p.findProc? (destination p req).name = some q ∧
    q.decl = decl ∧ names = prefix_ ++ [decl.sourceName] ∧ q.violation? policy r.nativeTypes = .ok (some issue) ∧
    policy.Issue r.nativeTypes q issue

private def Trails p r policy root (todo : CallRestrictions.Pending) :=
  ∀ i ps, (i,ps) ∈ todo → Path p r policy root i ps.reverse

private theorem advance_eq (r : CallRestrictions) (names : List String) (children : List ProcInstance)
    (rest : CallRestrictions.Pending) :
    r.advance names children rest =
      ((children.filter fun i => r.callEffect i.name i.types == .excluded).map (·,names)) ++ rest := by
  induction children with
  | nil => rfl
  | cons x xs ih =>
    cases h : r.callEffect x.name x.types == .excluded <;> simp [CallRestrictions.advance,h] at ih ⊢ <;> exact ih

private theorem excluded (v : EffectVerdict) (eq : (v == .excluded) = true) : v = .excluded := by
  cases v <;> first | rfl | contradiction

private theorem advance (prior : Path p r policy root req names.reverse)
    (body : p.findProc? (destination p req).name = some q)
    (valid : q.violation? policy r.nativeTypes = .ok none)
    (next : q.calleesAt (destination p req).types = .ok cs)
    (rest : Trails p r policy root pending) :
    Trails p r policy root (r.advance (q.decl.sourceName :: names) cs pending) := by
  intro i ps mem
  rw [advance_eq,List.mem_append] at mem
  rcases mem with new | old
  · obtain ⟨_,m,eq⟩ := List.mem_map.mp new
    cases eq
    obtain ⟨used,denied⟩ := List.mem_filter.mp m
    rw [List.reverse_cons]
    exact .next prior body valid ⟨q,body,(CheckedProc.calleesAt_iff next).mp used⟩ (excluded _ denied)
  exact rest i ps old

private theorem search {r : CallRestrictions} {p : Checked}
    (run : r.search p.methods policy p.proceduresByName todo seen = some (.ok (d,ps,why)))
    (paths : Trails p r policy root todo) : Located p r policy root d ps why := by
  let motive := fun (todo : CallRestrictions.Pending) (_ : Std.HashSet ProcInstance) (ans : Result CallRestrictions.Witness) =>
    ∀ d ps why, ans = .ok (d,ps,why) → Trails p r policy root todo → Located p r policy root d ps why
  refine CallRestrictions.search.partial_correctness r p.methods policy p.proceduresByName motive ?_
    todo seen _ run d ps why rfl paths
  intro next ih todo seen result hit d ps why eq trails
  subst result
  cases todo with
  | nil => cases hit
  | cons pair rest =>
    obtain ⟨req,names⟩ := pair
    have parent := trails req names List.mem_cons_self
    have tail : Trails p r policy root rest := fun i ns m => trails i ns (List.mem_cons_of_mem _ m)
    dsimp only at hit
    split at hit
    · exact ih _ _ _ hit _ _ _ rfl tail
    split at hit
    · exact ih _ _ _ hit _ _ _ rfl tail
    rename_i q body
    rw [Typing.Contracts.indexed] at body
    split at hit
    · cases hit
    · rename_i issue reason
      cases hit
      exact ⟨req,names.reverse,q,parent,body,rfl,List.reverse_cons ..,reason,CallPolicy.issue_at reason⟩
    rename_i valid
    split at hit
    · cases hit
    rename_i cs targets
    exact ih _ _ _ hit _ _ _ rfl (advance parent body valid targets tail)

theorem located {r : CallRestrictions} (run : r.witness p policy root = .ok (some (d,ps,why))) :
    Located p r policy root d ps why := by
  unfold CallRestrictions.witness at run
  split at run
  · cases run
  rename_i answer found
  cases answer <;> cases run
  apply search found
  intro i ns m
  cases List.mem_singleton.mp m
  exact .root

/-- The explanation consumed by a public rejection uses the final
    declaration or the source row of its violating instruction. -/
theorem explained {r : CallRestrictions} (run : r.explain p policy root = .ok message) (detail : message ≠ "") :
    ∃ d ps why, Located p r policy root d ps why ∧
      message = s!" ({String.intercalate " → " ps}, {why.reason} at {why.pc.elim d.location fun i => d.body[i]!.location})" := by
  unfold CallRestrictions.explain at run
  obtain ⟨_,found,run⟩ := Result.bind_ok run
  split at run
  · exact ⟨_,_,_,located found,(Except.ok.inj run).symm⟩
  exact (detail (Except.ok.inj run).symm).elim

end ViveProofs.Packages.Instances.Witness
