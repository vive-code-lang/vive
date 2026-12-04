-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Preservation
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.MethodNames
import Vive.Core.Check.Names

/-! Transport preservation claims between an allocated graph and
    the original plan used to check its sparse slots. -/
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

private theorem names {o : Origin} (ok : o.Produces src concrete excluded p) :
    (candidates o).map (·.decl.name) = p.procs.map (·.decl.name) := by
  have same := (inherit_undecorated (ByteLiterals.intern o.raw)).trans (intern_undecorated o.raw)
  have eq := congrArg (List.map (fun x : CheckedProc => x.decl.name)) same
  simp only [List.map_map] at eq
  change ((Methods.inheritPromises (ByteLiterals.intern o.raw)).procs.map (·.decl.name)) = o.raw.procs.map (·.decl.name) at eq
  rw [candidates,labels _ _ ok.bodies,ok.image,eq]

private theorem unique_keys {o : Origin} (ok : o.Produces src concrete excluded p) (distinct : (p.procs.map (·.decl.name)).Nodup) :
    ((candidates o).map (·.decl.name)).Nodup := (names ok).symm ▸ distinct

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

private theorem candidate {o : Origin} (ok : o.Produces src concrete excluded p) (uniq : (p.procs.map (·.decl.name)).Nodup)
    (named : p.findProc? n = some q) : ∃ b, o.Frame q b ∧ (keyed o)[n]? = some (b.decl,b.code) := by
  rw [Checked.findProc?_eq] at named
  obtain ⟨d,mem,b,hit,f⟩ := ok.frame (List.mem_of_find?_eq_some named)
  have is_ := List.find?_some named
  have id_ := congrArg Proc.name f.decl
  change q.decl.name = (o.candidate b).decl.name at id_
  have label := id_.symm.trans (beq_iff_eq.mp is_)
  have row := indexed (unique_keys ok uniq) (included mem hit)
  rw [label] at row
  exact ⟨_,f,row⟩

private theorem origin {o : Origin} (ok : o.Produces src concrete excluded p) (uniq : (p.procs.map (·.decl.name)).Nodup)
    (named : p.findProc? n = some q) (found : CallFrame.bodies p n = some code) :
    ∃ b, o.Frame q b ∧ lookup o n = some b.code := by
  have allowed : CallFrame.body? p.methods q.decl q.code = some code := by
    rw [CallFrame.bodies_eq,named] at found
    exact found
  obtain ⟨raw,f,row⟩ := candidate ok uniq named
  have ms : p.methods = o.raw.methods := by rw [ok.image,Methods.inherit_methods,ByteLiterals.intern_methods]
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

private theorem published {o : Origin} (ok : o.Produces src concrete excluded p) (uniq : (p.procs.map (·.decl.name)).Nodup)
    (hit : (keyed o)[n]? = some (d,code)) :
    ∃ q, p.findProc? n = some q ∧ ∃ raw, o.Frame q raw ∧ raw.decl = d ∧ raw.code = code := by
  have has : n ∈ keyed o := by simpa [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]
  simp only [keyed,Std.HashMap.mem_ofList,List.map_map,List.contains_iff_mem] at has
  change n ∈ (candidates o).map (·.decl.name) at has
  rw [names ok] at has
  obtain ⟨q,mem,name⟩ := List.mem_map.mp has
  have named : p.findProc? n = some q := by rw [←name]; exact findDecl?_named uniq mem
  obtain ⟨raw,frame,read_⟩ := candidate ok uniq named
  exact ⟨q,named,raw,frame,Prod.mk.inj (Option.some.inj (read_.symm.trans hit))⟩

private theorem allocated {o : Origin} (ok : o.Produces src concrete excluded p) (uniq : (p.procs.map (·.decl.name)).Nodup)
    (found : lookup o n = some xs) :
    ∃ q raw, p.findProc? n = some q ∧ o.Frame q raw ∧ raw.code = xs ∧ CallFrame.bodies p n = some q.code := by
  unfold lookup at found
  cases hit : (keyed o)[n]? <;> rw [hit] at found
  · contradiction
  rename_i dc
  obtain ⟨d,code⟩ := dc
  obtain ⟨q,named,raw,frame,rfl,rfl⟩ := published ok uniq hit
  change CallFrame.body? o.raw.methods raw.decl raw.code = some xs at found
  have body : raw.code = xs := by unfold CallFrame.body? at found; split at found <;> first | contradiction | exact Option.some.inj found
  refine ⟨q,raw,named,frame,body,?_⟩
  have ms : p.methods = o.raw.methods := by rw [ok.image,Methods.inherit_methods,ByteLiterals.intern_methods]
  have eq := congrArg (fun d => CallFrame.body? o.raw.methods d q.code) frame.decl
  change CallFrame.body? o.raw.methods q.decl q.code = CallFrame.body? o.raw.methods raw.decl q.code at eq
  rw [CallFrame.bodies_eq,named,ms]
  exact eq.trans (replacement found q.code)

private theorem closed (o : Origin) (b : Body) : CallFrame.closed (lookup o) (o.batch.plan b) := by
  have empty : CallFrame.closed (lookup o) {} := by simp [CallFrame.closed]
  unfold Bodies.plan
  split
  · exact empty
  change CallFrame.closed (lookup o) (CallFrame.inferFrom (lookup o) (wants o))
  unfold CallFrame.inferFrom
  split
  · exact empty
  exact CallFrame.solve_closed

/-- On the claims in the supplied plan, a successful original check
    remains successful after frame allocation. -/
def Origin.PreservesPlan (o : Origin) (p : Checked) (plan : CallFrame.Plan) :=
  ∀ key ∈ plan.toList, ∀ q, p.findProc? key.1 = some q → ∀ raw, o.Frame q raw →
    CallFrame.checks (fun _ => some raw.code) plan key → CallFrame.checks (fun _ => some q.code) plan key

theorem Origin.Produces.emitted_plan {o : Origin} (ok : o.Produces src concrete excluded p)
    (uniq : (p.procs.map (·.decl.name)).Nodup) (carry : o.PreservesPlan p (o.batch.plan b)) :
    CallFrame.validates p (o.batch.plan b) := by
  apply List.all_eq_true.mpr
  intro key mem
  have old := List.all_eq_true.mp (closed o b) key mem
  obtain ⟨xs,query,_⟩ := CallFrame.checks_iff.mp old
  obtain ⟨q,raw,named,frame,rfl,issued⟩ := allocated ok uniq query
  have passed := carry key mem q named raw frame (by simpa only [CallFrame.checks,query] using old)
  simpa only [CallFrame.checks,issued] using passed

/-- A matching published worker has exactly the code determined by
    the original resolution row and the batch’s signature environment. -/
theorem Origin.Produces.emitted_code {o : Origin} (ok : o.Produces src concrete excluded p)
    (uniq : (p.procs.map (·.decl.name)).Nodup) (decl : d ∈ o.source.procs)
    (resolved : resolveBody o.source o.scope o.raw.methods d = .ok b) (frame : o.Frame q (o.candidate b)) :
    ∃ t, p.findProc? q.decl.name = some t ∧ t.code = q.code := by
  obtain ⟨t,named,_,sh,head,code⟩ := published ok uniq (indexed (unique_keys ok uniq) (included decl resolved))
  have name := congrArg Proc.name frame.decl
  change q.decl.name = (o.candidate b).decl.name at name
  refine ⟨t,by rwa [name],?_⟩
  rw [CheckedProc.code,CheckedProc.code,sh.graph,frame.graph,head,code]

/-- Every original claim demanded by the emitted body is recovered by
    the full graph’s greatest preservation plan. -/
theorem Origin.Produces.emitted_promise {o : Origin} (ok : o.Produces src concrete excluded p)
    (uniq : (p.procs.map (·.decl.name)).Nodup) (decl : d ∈ o.source.procs)
    (resolved : resolveBody o.source o.scope o.raw.methods d = .ok b) (frame : o.Frame q (o.candidate b))
    (needed : CallFrame.formal k ∈ CallFrame.demands q.code) (present : (o.batch.plan (o.candidate b)).contains k)
    (carry : o.PreservesPlan p (o.batch.plan (o.candidate b))) : (CallFrame.infer p).contains k := by
  obtain ⟨_,found,yes⟩ := ok.emitted_code uniq decl resolved frame
  rw [←yes] at needed
  exact Std.HashSet.mem_iff_contains.mp ((CallFrame.infer_iff (findDecl?_member found).1 needed).mpr
    ⟨_,ok.emitted_plan uniq carry,Std.HashSet.mem_iff_contains.mpr present⟩)

private theorem conditional (b : Bool) (xs : List α) : (if b then xs else []) ⊆ xs := by cases b <;> simp

private theorem local_demands (listed : b ∈ candidates o) : b.needs ⊆ CallFrame.demands b.code := by
  obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp listed
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  cases y <;> try contradiction
  cases eq
  exact conditional _ _

/-- The first requested formal and each forwarding edge of a
    pre-allocation claim correspond to emitted worker sites. -/
theorem Origin.Produces.emitted_demand {o : Origin} (ok : o.Produces src concrete excluded p)
    (uniq : (p.procs.map (·.decl.name)).Nodup)
    (roots : ∀ q b, o.Frame q b → CallFrame.demands b.code ⊆ CallFrame.demands q.code)
    (edges : ∀ q b, o.Frame q b → ∀ slot, CallFrame.forwards b.code slot ⊆ CallFrame.forwards q.code slot)
    (hit : k ∈ o.batch.plan b) : CallFrame.Requested p (CallFrame.formal k) := by
  have follows {f} (path : CallFrame.Demanded (lookup o) (wants o) f) : CallFrame.Requested p f := by
    induction path with
    | root mem =>
      obtain ⟨v,listed,ask⟩ := List.mem_flatMap.mp mem
      obtain ⟨q,named,raw,frame,_,code⟩ := published ok uniq (indexed (unique_keys ok uniq) listed)
      have needed := local_demands listed ask
      rw [←code] at needed
      exact .root (List.mem_flatMap.mpr ⟨q,(findDecl?_member named).1,roots q raw frame needed⟩)
    | @step i _ _ _ e mem reach =>
      cases Except.ok.inj e
      cases found : lookup o i.1
      · simp [CallFrame.children,found] at mem
      obtain ⟨q,raw,_,frame,rfl,issued⟩ := allocated ok uniq found
      refine .step reach rfl ?_
      simp only [CallFrame.children,found,issued,Option.elim_some] at mem ⊢
      exact edges q raw frame _ mem
  apply follows
  unfold Bodies.plan at hit
  split at hit
  · simp at hit
  exact CallFrame.inferFrom_reached hit

end Vive.Core.Admission
