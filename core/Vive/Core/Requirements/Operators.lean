-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Obligations
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Result.Lists
import Vive.Core.Typing.PermissionCases

/-! Every structural duty at a feasible ordinary instruction is
    validated by its source use or by a forwarded declared bound. -/
namespace Vive.Core.Requirements

open Typing (Duty Permit)

theorem operand (p : Checked) (q : CheckedProc) (plan) (i) :
    (Typing.env p q.decl plan).ty i = q.decl.slots[i]!.ty := by
  simp only [Typing.env,Typing.Env.ty,Typing.Env.slot,List.getElem?_toArray,List.getElem!_eq_getElem?_getD]

abbrev at_ (ctx : Context) := select ctx.procs ctx.faults

theorem selected {q : CheckedProc} (seen : q.LocalBody) (live : ProcFlow.Visited q.code pc)
    (ins_ : q.code[pc]? = some ins) (site : at_ ctx ins pc = some s)
    (read_ : q.filterMapReachable (at_ ctx) = .ok sites) : s ∈ sites := by
  obtain ⟨_,ok,eq⟩ := Result.bind_ok read_
  cases Except.ok.inj eq
  rw [CheckedProc.bodyFlow_local seen] at ok
  exact (ProcFlow.selectLive_iff ok _).mpr ⟨pc,ins,live,ins_,site⟩

namespace Inference

variable (r : Inference p instances seeds table)

theorem sites (q_ : q ∈ p.procs) : ∃ b ∈ r.bodies, ∃ sites, prep r.ctx q = .ok b ∧ q.filterMapReachable (at_ r.ctx) = .ok sites := by
  obtain ⟨b,h,prep_⟩ := Result.mapM_keeps r.prepared q_
  obtain ⟨_,scan,_⟩ := Result.bind_ok prep_
  exact ⟨b,h,_,prep_,scan⟩

theorem site (proc : q ∈ p.procs) (seen : q.LocalBody) (live : ProcFlow.Visited q.code pc)
    (ins_ : q.code[pc]? = some ins) (site_ : at_ r.ctx ins pc = some s)
    (use_ : u ∈ s.uses q p) (need : immediate r.ctx q.decl.name u.goal = some duty) :
    Valid p.records duty.1 duty.2 := by
  obtain ⟨b,_,xs,prep_,read_⟩ := r.sites proc
  obtain ⟨_,reduced,_⟩ := (prepared_uses prep_ read_).1 s (selected seen live ins_ site_ read_) _ use_
  exact checked_duty reduced need

end Inference

def Emits (ctx : Context) (q : CheckedProc) (pc : Nat) (ins : Instr) (duty : Permit) :=
  ∃ s u, at_ ctx ins pc = some s ∧ u ∈ s.uses q ctx.program ∧ u.goal = .property duty.1.property duty.2

private theorem bulk {ctx : Context} {q : CheckedProc} {op : Op}
    (copies : bulkUses op = some (i,ks)) (buf : q.decl.slots[i]!.ty = .buf t) (has : k.property ∈ ks)
    (read_ : at_ ctx (.step op yes no) pc = some ⟨pc,.step op yes no,none,none,none⟩) :
    Emits ctx q pc (.step op yes no) (k,t) := by
  refine ⟨_,Use.direct (.property k.property t) q.decl.body[pc]!.location "buffer element copy",read_,?_,rfl⟩
  unfold Site.uses
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp only [copies,buf,bind,Option.bind,pure,Option.getD_some]
  exact List.mem_map_of_mem has

private theorem equalSlice {ctx : Context} {q : CheckedProc} (src : q.decl.slots[i]!.ty = .slice t) :
    Emits ctx q pc (.step (.equalViews dst i j) yes no) (.integer,t) :=
  ⟨_,_,rfl,Site.equalUse src,rfl⟩

theorem emits {ctx : Context} {q : CheckedProc} (use_ : d ∈ Typing.usedBy (Typing.env ctx.program q.decl plan) op) :
    (∃ n ts args windows, op = .call n ts args windows) ∨ Emits ctx q pc (.step op yes no) d := by
  dutyCases op at use_
  case call => exact .inl ⟨_,_,_,_,rfl⟩
  all_goals simp only [List.mem_singleton,operand] at use_
  all_goals first | (subst d; exact .inr ⟨_,_,rfl,List.mem_cons_self,rfl⟩) | skip
  all_goals split at use_ <;> try contradiction
  all_goals rename_i t buf
  all_goals right
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at use_
  all_goals first | subst d | rcases use_ with rfl | rfl
  all_goals try exact equalSlice buf
  all_goals apply bulk (buf := buf) (read_ := rfl) rfl <;> simp [Duty.property]

theorem Property.parameter (k : Property) (rs : List Record) (x : String) :
    k.parameters rs (.var x) = some [x] := by
  cases k <;> try rfl
  simp [Property.parameters,ObjectShape.ofType,Except.toOption,ObjectShape.parameters,pure,Except.pure,Ty.isScalar,bind,Except.bind]

theorem Inference.declared (r : Inference p instances seeds table) (proc : q ∈ p.procs) (bound : (k,x) ∈ bounds q.decl) :
    Has r.facts q.decl.name (.property k (.var x)) := by
  let u := Use.direct (.property k (.var x)) q.decl.location "declared bound"
  have item : u ∈ Requirements.declared q.decl := List.mem_map_of_mem bound
  have direct : u ∈ initialUses r.ctx q := by
    simp [initialUses,item]
  obtain ⟨b,hb,ok⟩ := Result.mapM_keeps r.prepared proc
  obtain ⟨fs,yes,mem⟩ := prepared_all (ctx := r.ctx) ok (u := u) (by simp [localUses,direct])
  obtain ⟨ps,some_,all⟩ := property_reduced (kind := k) (ty := .var x) rfl yes (fun f h => r.least.2.1.root _ hb f (mem h))
  rw [Property.parameter] at some_
  cases Option.some.inj some_
  exact all _ List.mem_cons_self

theorem Inference.edge (r : Inference p instances seeds table) (proc : q ∈ p.procs) (seen : q.LocalBody)
    (live : ProcFlow.Visited q.code pc) (read_ : q.code[pc]? = some (.step (.call name ts args w) yes no))
    (callee : p.findProc? name = some target) (used : target.decl.params.zip ts ≠ []) :
    ∃ b ∈ r.bodies, (name,Call.mk q.decl.name q.decl.body[pc]!.location (target.decl.params.zip ts)) ∈ b.calls := by
  obtain ⟨b,hb,sites,prep_,scan⟩ := r.sites proc
  let ins : Instr := .step (.call name ts args w) yes no
  obtain ⟨s,h⟩ : ∃ s, at_ r.ctx ins pc = some s := ⟨_,rfl⟩
  have nonempty : ts ≠ [] := by rintro rfl; simp at used
  refine ⟨b,hb,(prepared_uses prep_ scan).2 s (selected seen live read_ h scan) _ ?_⟩
  unfold at_ select at h
  cases Option.some.inj h
  have found : r.ctx.procs[name]? = some target := (Typing.Contracts.indexed p name).trans callee
  simp [Site.call,ins,nonempty,found,used,guard]

theorem Inference.bound (r : Inference p instances seeds table) (proc : q ∈ p.procs) (seen : q.LocalBody)
    (live : ProcFlow.Visited q.code pc) (read_ : q.code[pc]? = some (.step (.call name ts args w) yes no))
    (callee : p.findProc? name = some target) (bound : (k.property,n) ∈ bounds target.decl) :
    Valid p.records k ((Ty.var n).subst (target.decl.params.zip ts)) := by
  rw [Ty.subst]
  cases hit : (target.decl.params.zip ts).lookup n with
  | none => simp [Valid,Property.parameter]
  | some t =>
    obtain ⟨as,bs,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have member : (n,t) ∈ target.decl.params.zip ts := by simp [eq]
    obtain ⟨b,hb,edge⟩ := r.edge proc seen live read_ callee (by simp [eq])
    rw [Checked.findProc?_eq] at callee
    obtain ⟨f,hf,label,goal⟩ := r.declared (List.mem_of_find?_eq_some callee) bound
    have found := List.find?_some callee
    have id_ : f.procedure = name := label.trans (beq_iff_eq.mp found)
    obtain ⟨_,forwarded,all⟩ := r.least.2.1.call b hb f hf _ (id_ ▸ edge)
    obtain ⟨_,valid,_⟩ := forwarded_property goal member forwarded all
    change (k.property.parameters r.ctx.program.records t).isSome = true
    rw [valid]; rfl

/-- The actual call graph covers all operator duties at feasible sites,
    including declared bounds under caller substitution. -/
theorem Inference.operation (r : Inference p instances seeds table) (proc : q ∈ p.procs) (seen : q.LocalBody)
    (live : ProcFlow.Visited q.code pc) (read_ : q.code[pc]? = some (.step op yes no))
    (uses : d ∈ Typing.usedBy (Typing.env p q.decl plan) op) : Valid p.records d.1 d.2 := by
  rcases emits (ctx := r.ctx) uses with ⟨n,ts,args,w,rfl⟩ | ⟨s,u,selected_,present,eq⟩
  · dsimp only [Typing.usedBy,Typing.env] at uses
    cases found : p.findProc? n <;> simp only [found,Option.map,Option.toList,List.flatMap_nil,List.flatMap_singleton] at uses
    · contradiction
    obtain ⟨⟨kind,x⟩,member,rfl⟩ := List.mem_map.mp uses
    apply r.bound proc seen live read_ found
    have mapped := List.mem_map_of_mem (f := fun (k,n) => (propertyOf k,n)) member
    cases kind <;> exact mapped
  exact r.site proc seen live read_ selected_ present (by simp [eq,immediate])

def Covers (ctx : Context) (caller : String) (blocked : String → List Ty → Bool) (ins : Instr) : Prop :=
  ∀ n ts args w yes no, ins = .step (.call n ts args w) yes no → blocked n ts → settles ctx caller ⟨n,ts⟩

private theorem onFault {ins : Instr} (ok : Covers ctx caller blocked ins)
    (fault : ins.faultArgsWith blocked = some passed) :
    ∃ s, at_ ctx ins pc = some s ∧ s.pc = pc ∧
      (s.transferred = some passed ∨ ∃ a, settles ctx caller a ∧ s.conditional = some (a,passed)) := by
  cases ins <;> try contradiction
  case' step op _ _ => cases op <;> try contradiction
  case step.call yes no n ts args w =>
    dsimp only [Instr.faultArgsWith] at fault
    split at fault <;> try contradiction
    rename_i active
    have effect := ok n ts args w yes no rfl active
    cases Option.some.inj fault
    refine ⟨_,rfl,rfl,?_⟩
    dsimp only [at_,select]
    cases h : ctx.faults.callEffect n ts <;> simp_all [settles] <;> decide
  all_goals exact ⟨_,rfl,rfl,.inl fault⟩

theorem Inference.release (r : Inference p instances seeds table) (proc : q ∈ p.procs) (seen : q.LocalBody)
    (live : ProcFlow.Visited q.code pc) (read_ : q.code[pc]? = some ins)
    (ok : Covers r.ctx q.decl.name blocked ins) (fault : ins.faultArgsWith blocked = some passed)
    (owns : i ∈ q.unwindAt pc) (held : i ∉ passed) : Valid p.records .dispose ((Typing.env p q.decl plan).ty i) := by
  rw [operand]
  obtain ⟨s,site_,atPC,e⟩ := onFault (pc := pc) ok fault
  let t := q.decl.slots[i]!.ty
  have have_ : t ∈ s.held q passed := by
    unfold Site.held
    exact List.mem_map.mpr ⟨i,by simp [atPC,owns,held],rfl⟩
  rcases e with discard | ⟨app,required,cond⟩
  · have yes : t ∈ s.disposals q := by simp [Site.disposals,discard,have_]
    exact r.site (duty := (.dispose,t)) proc seen live read_ site_
      (List.mem_append_right _ (List.mem_map_of_mem yes)) rfl
  exact r.site (duty := (.dispose,t)) proc seen live read_ site_ (local_guard cond have_) (by simp [Site.guarded,Use.direct,immediate,required])

end Vive.Core.Requirements
