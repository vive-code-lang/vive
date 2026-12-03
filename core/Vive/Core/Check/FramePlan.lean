-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Preservation
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.MethodNames

/-! Transport preservation claims from an allocated graph to the
    original plan used to check its sparse slots. -/
namespace Vive.Core.Admission

private def candidates (o : Origin) := o.batch.resolved.filterMap Except.toOption

private def keyed (o : Origin) := Std.HashMap.ofList ((candidates o).map fun b => (b.decl.name,b.decl,b.code))

private def lookup (o : Origin) (n : String) := (keyed o)[n]?.bind fun (d,code) => CallFrame.body? o.raw.methods d code

private def wants (o : Origin) := (candidates o).flatMap Body.needs

private theorem included {o : Origin} (hit : d ∈ o.source.procs)
    (ok : resolveBody o.source o.scope o.raw.methods d = .ok b) : o.candidate b ∈ candidates o := by
  apply List.mem_filterMap.mpr
  refine ⟨.ok (o.candidate b),?_,rfl⟩
  apply List.mem_map.mpr
  exact ⟨.ok b,List.mem_map.mpr ⟨d,hit,ok⟩,rfl⟩

private theorem labels (c : Bodies) (xs : List (Result Body)) (ran : xs.mapM (c.inspect excluded) = .ok ys) :
    (xs.filterMap Except.toOption).map (·.decl.name) = ys.map (·.decl.name) := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj ran; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨_,one,run⟩ := Result.bind_ok ran
    obtain ⟨_,done,out⟩ := Result.bind_ok run
    cases Except.ok.inj out
    cases x
    · contradiction
    have eq := (Bodies.inspection one).1
    simp [Except.toOption,eq,ih done]

private theorem unique_keys {o : Origin} (ok : o.Produces src concrete excluded p) (distinct : (p.procs.map (·.decl.name)).Nodup) :
    ((candidates o).map (·.decl.name)).Nodup := by
  have same := (inherit_undecorated (ByteLiterals.intern o.raw)).trans (intern_undecorated o.raw)
  have eq := congrArg (List.map (fun x : CheckedProc => x.decl.name)) same
  simp only [List.map_map] at eq
  change ((Methods.inheritPromises (ByteLiterals.intern o.raw)).procs.map (·.decl.name)) = o.raw.procs.map (·.decl.name) at eq
  rw [ok.image,eq] at distinct
  rw [candidates,labels _ _ ok.bodies]
  exact distinct

private theorem indexed {o : Origin} (uniq : ((candidates o).map (·.decl.name)).Nodup) (row : b ∈ candidates o) :
    (keyed o)[b.decl.name]? = some (b.decl,b.code) := by
  apply Std.HashMap.getElem?_ofList_of_mem (k := b.decl.name) (by simp)
  · simpa [List.Nodup,List.pairwise_map] using uniq
  · exact List.mem_map_of_mem row

private theorem discovery (o : Origin) : ∃ xs, CallFrame.discovery (lookup o) (wants o) = .ok xs := by
  apply CallFrame.discoverable _ _ ((keyed o).toList.map (·.2.2))
  intro n code hit
  cases e : (keyed o)[n]? with
  | none => simp [lookup,e] at hit
  | some row =>
    obtain ⟨d,body⟩ := row
    simp only [lookup,e,Option.bind,CallFrame.body?] at hit
    split at hit <;> try contradiction
    have eq : body = code := Option.some.inj hit
    subst code
    exact List.mem_map.mpr ⟨(n,d,body),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e,rfl⟩

private theorem replacement (old : CallFrame.body? ms d xs = some code) (ys : Array Instr) :
    CallFrame.body? ms d ys = some ys := by
  unfold CallFrame.body? at *
  split <;> simp_all

private theorem origin {o : Origin} (ok : o.Produces src concrete excluded p) (uniq : (p.procs.map (·.decl.name)).Nodup)
    (named : p.findProc? n = some q) (found : CallFrame.bodies p n = some code) :
    ∃ b, o.Frame q b ∧ lookup o n = some b.code := by
  have allowed : CallFrame.body? p.methods q.decl q.code = some code := by
    rw [CallFrame.bodies_eq,named] at found
    exact found
  rw [Checked.findProc?_eq] at named
  obtain ⟨d,mem,b,hit,f⟩ := ok.frame (List.mem_of_find?_eq_some named)
  have is_ := List.find?_some named
  have id_ := congrArg Proc.name f.decl
  change q.decl.name = (o.candidate b).decl.name at id_
  have label := id_.symm.trans (beq_iff_eq.mp is_)
  have row := indexed (unique_keys ok uniq) (included mem hit)
  rw [label] at row
  have ms : p.methods = o.raw.methods := by rw [ok.image,Methods.inherit_methods,ByteLiterals.intern_methods]
  let raw := o.candidate b
  have eq := congrArg (fun d => CallFrame.body? p.methods d raw.code) f.decl
  change CallFrame.body? p.methods q.decl raw.code = CallFrame.body? p.methods raw.decl raw.code at eq
  refine ⟨raw,f,?_⟩
  simp only [lookup,row,Option.bind_some,←ms]
  exact eq.symm.trans (replacement allowed raw.code)

/-- A validated set transports if the allocation preserved its demanded
    checks on each eligible named body. This includes mutually dependent
    claims and preserves the outcome side of each claim. -/
theorem Origin.Produces.promise {o : Origin} (ok : o.Produces src concrete excluded p) (uniq : (p.procs.map (·.decl.name)).Nodup)
    (decl : d ∈ o.source.procs) (hit : resolveBody o.source o.scope o.raw.methods d = .ok b)
    (ask : CallFrame.formal k ∈ (o.candidate b).needs) (valid : CallFrame.validates p plan) (has : plan.contains k)
    (carry : ∀ key ∈ plan.toList, ∀ q, p.findProc? key.1 = some q → ∀ body, o.Frame q body →
      CallFrame.checks (fun _ => some q.code) plan key → CallFrame.checks (fun _ => some body.code) plan key) :
    (o.batch.plan (o.candidate b)).contains k := by
  have good : CallFrame.closed (lookup o) plan := by
    apply List.all_eq_true.mpr
    intro key mem
    have checked_ := List.all_eq_true.mp valid key mem
    obtain ⟨raw,found,_⟩ := CallFrame.checks_iff.mp checked_
    obtain ⟨q,at_,rfl⟩ := CallFrame.body_of found
    rw [←Checked.findProc?_eq] at at_
    obtain ⟨body,issued,precursor⟩ := origin ok uniq at_ found
    have made := carry key mem q at_ body issued (by simpa only [CallFrame.checks,found] using checked_)
    simpa only [CallFrame.checks,precursor] using made
  have demanded : CallFrame.formal k ∈ wants o := List.mem_flatMap.mpr ⟨_,included decl hit,ask⟩
  have enable_ : (o.candidate b).needs.isEmpty = false := by cases h : (o.candidate b).needs <;> simp_all
  simp only [Bodies.plan,enable_,Bool.false_eq_true,if_false]
  obtain ⟨_,done⟩ := discovery o
  exact Std.HashSet.mem_iff_contains.mp (CallFrame.inferFrom_greatest done demanded good (Std.HashSet.mem_iff_contains.mpr has))

end Vive.Core.Admission
