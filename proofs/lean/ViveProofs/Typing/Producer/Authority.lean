-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Canonical
import ViveProofs.Typing.Producer.Grants
import ViveProofs.Typing.Declarations

/-! Structural duties for ordinary procedures. At a potential fault,
    use the actual unwind set, whose fidelity follows from the source
    flow proof. Repeated and guarded inputs require read-only forwarding. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

def possibleUses (g : Env) (names : Faults.Set) (q : CheckedProc) (pc : Nat) (ins : Instr) :=
  needs g {faulty := names} q pc ins

private def bodyUses (p : Checked) (plan : CallFrame.Plan) (names : Faults.Set) (q : CheckedProc) :=
  let g := env p q.decl plan
  declaredUses g ++ q.code.toList.zipIdx.flatMap (fun (ins,pc) => possibleUses g names q pc ins)

def requirements (p : Checked) (plan : CallFrame.Plan) :=
  p.procs.flatMap (bodyUses p plan (Faults.potential p))

theorem starts (mem : q ∈ p.procs) : declaredUses (env p q.decl plan) ⊆ requirements p plan :=
  fun _ h => List.mem_flatMap.mpr ⟨q,mem,List.mem_append_left _ h⟩

theorem required (names : n.faulty = Faults.potential p) (mem : q ∈ p.procs)
    (fetch : q.code[pc]? = some ins) :
    needs (env p q.decl plan) n q pc ins ⊆ requirements p plan := by
  intro v hv
  have got : v ∈ possibleUses (env p q.decl plan) n.faulty q pc ins := hv
  rw [names] at got
  refine List.mem_flatMap.mpr ⟨q,mem,List.mem_append_right _ ?_⟩
  exact List.mem_flatMap.mpr ⟨(ins,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch),got⟩

def sharedInputs (p : Checked) (plan : CallFrame.Plan) :=
  p.procs.flatMap fun q => Contracts.guarded (env p q.decl plan) ++ q.code.toList.flatMap repeated

private theorem guarded (mem : q ∈ p.procs) : Contracts.guarded (env p q.decl plan) ⊆ sharedInputs p plan :=
  fun _ h => List.mem_flatMap.mpr ⟨q,mem,List.mem_append_left _ h⟩

private theorem aliased (mem : q ∈ p.procs) (ins_ : ins ∈ q.code.toList) : repeated ins ⊆ sharedInputs p plan :=
  fun _ h => List.mem_flatMap.mpr ⟨q,mem,List.mem_append_right _ (List.mem_flatMap.mpr ⟨ins,ins_,h⟩)⟩

def Sharing (p : Checked) (plan : CallFrame.Plan) :=
  Contracts.Shares p (fun _ _ => true) (sharedInputs p plan)

instance : Decidable (Sharing p plan) := by unfold Sharing; infer_instance

private theorem retains (ok : Retains p (fun _ _ => true) sh) : Retains p on sh := by
  intro key mem
  obtain ⟨q,found,s,slot,keeps,forwards_⟩ := ok key mem
  exact ⟨q,found,s,slot,keeps,fun site use _ => forwards_ site use rfl⟩

def Interface (p : Checked) (plan : CallFrame.Plan) (q : CheckedProc) :=
  let g := env p q.decl plan
  Signature g ∧ (∀ i ∈ ScalarInputs.readPositions q.decl, Found q.decl.args[i]? fun s => s.live) ∧
    (∀ cb ∈ q.decl.callback.toList, Found (g.callee cb.1) fun target => cb.2.length = target.params.length) ∧
    (if body q then 0 < q.code.size else q.code.isEmpty = true)

def Static (p : Checked) (plan : CallFrame.Plan) :=
  Contracts.Authorizes p.records (requirements p plan) ∧ Sharing p plan ∧ Capabilities.Supported p ∧
    ∀ q ∈ p.procs, Interface p plan q

instance : Decidable (Interface p plan q) := by unfold Interface; infer_instance
instance : Decidable (Static p plan) := by unfold Static; infer_instance

theorem primitive_needs (g : Env) (notes : Notes) (q : CheckedProc) (pc) :
    usedBy g op ⊆ needs g notes q pc (.step op y n) := by
  intro v hv
  dsimp only [needs]
  split <;> try apply List.mem_append_left
  all_goals cases op <;> first | exact hv | contradiction


private theorem instruction_uses (mem : q ∈ p.procs) {pc : Nat} (hit : q.code[pc]? = some (.step op y n)) :
    usedBy (env p q.decl plan) op ⊆ requirements p plan := by
  let g := env p q.decl plan
  intro v hv
  refine List.mem_flatMap.mpr ⟨q,mem,List.mem_append_right _ ?_⟩
  refine List.mem_flatMap.mpr ⟨(.step op y n,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit),?_⟩
  exact primitive_needs g _ q pc hv

/-- All permissions needed for the parent-liveness induction are among
    the ordinary declaration and instruction requirements. -/
theorem Static.positionPermissions (ok : Static p plan) (mem : q ∈ p.procs) :
    PositionPermissions (env p q.decl plan) q.code := by
  let g := env p q.decl plan
  obtain ⟨_,ps,closed,allowed⟩ := ok.1
  have secure : Protects g := fun _ => closed.protects (fun _ h => allowed _ (starts mem h))
  have headers : Headers g := by
    intro n d found
    obtain ⟨target,hit,rfl⟩ := Option.map_eq_some.mp found
    rw [Checked.findProc?_eq] at hit
    exact (ok.2.2.2 target (List.mem_of_find?_eq_some hit)).1
  refine ⟨secure,fun pc op y n _ hit => decide_eq_true ?_⟩
  exact ⟨headers.atOp op,closed.noScopedCopies (fun _ h => allowed _ (instruction_uses mem hit h))⟩

def activeInputs (p : Checked) (n : Notes) := Contracts.roots p n Contracts.guarded (fun _ _ _ _ ins => repeated ins)

theorem active_contained {n : Notes} : activeInputs p n ⊆ sharedInputs p n.plan := by
  apply (Contracts.all_roots (· ∈ sharedInputs p n.plan)).mpr
  exact fun _ mem => ⟨guarded mem,fun _ _ _ _ hit => aliased mem (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))⟩

theorem shares_active {n : Notes} (h : Contracts.Shares p n.active (sharedInputs p n.plan)) :
    Contracts.Shares p n.active (activeInputs p n) := by
  obtain ⟨xs,ok,all⟩ := h
  exact ⟨xs,ok,fun _ m => all _ (active_contained m)⟩


/-- Authorities for the exact active frame table and its fault policy. -/
structure IssuedPolicy (p : Checked) (n : Notes) : Prop where
  permissions : Contracts.Authorizes p.records (Contracts.roots p n declaredUses needs)
  shared : Contracts.Shares p n.active (activeInputs p n)
  faults : Faults.Policy p n n.faulty
  grants : protocols p → ∀ q ∈ p.procs, ∃ held, Protocols p q held n.faulty
  interfaces : ∀ q ∈ p.procs, Interface p n.plan q

private theorem issued_procedure (bodies : Bodies p n.plan) (seen : Contexts p n.plan p.procs n.frames)
    (distinct : (p.procs.map (·.decl.name)).Nodup) (names : Faults.Policy p n n.faulty)
    (uses_ : ∀ u ∈ Contracts.roots p n declaredUses needs, u ∈ n.permissions)
    (shares : ∀ i ∈ activeInputs p n, i ∈ n.shared) (mem : q ∈ p.procs)
    (header_ : Interface p n.plan q) : Procedure p n q := by
  obtain ⟨declared,instruction⟩ := (Contracts.all_roots _).mp uses_ q mem
  obtain ⟨guards,alias_⟩ := (Contracts.all_roots _).mp shares q mem
  obtain ⟨sig,readonly,callback,size⟩ := header_
  refine ⟨⟨sig,declared,?_,names.native _ mem,?_⟩,?_⟩
  · intro i hi
    obtain ⟨slot,found,live⟩ := readonly i hi
    have aliases := Contracts.guarded_iff.mp guards
    exact ⟨slot,found,live,aliases i hi slot found⟩
  · intro cb h
    obtain ⟨target,found,arity⟩ := callback cb h
    exact ⟨target,found,arity,names.callback _ mem cb h⟩
  by_cases impl : body q
  · simp only [impl,if_true] at size ⊢
    obtain ⟨t,lookup,rows,ops⟩ := bodies.installed seen distinct mem impl
    have at_ : n.point q.decl.name = Flow.lookup t := by
      funext i
      simp [Notes.point,lookup,Flow.lookup]
    have best := rows.principal
    rw [←at_] at rows best ops
    refine ⟨size,best.1.entry size,?_⟩
    intro pc hi pt attached
    have op := getElem?_pos q.code pc hi
    have active : n.active q.decl.name pc := by simp [Notes.active,attached]
    have allowed : Permitted (env p q.decl n.plan) n q pc q.code[pc] :=
      ⟨alias_ pc _ impl active op,names.event _ mem _ _ impl active op,instruction pc _ impl active op⟩
    exact ⟨rows.row hi attached,_,op,allowed,ops _ _ _ attached op,best.1.next _ _ _ attached op⟩
  simpa only [impl,if_false] using size

theorem IssuedPolicy.implicit (ok : IssuedPolicy p basis) (seen : Contexts p basis.plan p.procs basis.frames)
    (bodies : Bodies p basis.plan) (valid : CallFrame.validates p basis.plan)
    (nominal : ViveProofs.Typing.Nominals p.records) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (entry : Found (p.findProc? root) (fun q => body q)) : ∃ n, Implicit p root basis.plan n := by
  obtain ⟨growth,ps,closed,uses_⟩ := ok.permissions
  obtain ⟨shared,keeps,shares⟩ := ok.shared
  let n := {basis with shared,permissions := ps,grants := Authority.all p basis.faulty}
  refine ⟨n,growth,rfl,seen,entry,distinct,nominal.distinct,nominal.fields,valid,closed,keeps,?_,?_⟩
  · exact fun on q mem => Authority.supplied on distinct mem (ok.grants on q mem)
  exact fun q mem => issued_procedure (n := n) bodies seen distinct ⟨ok.faults.native,ok.faults.callback,ok.faults.event⟩ uses_ shares mem (ok.interfaces q mem)

private theorem potential (known : n.faulty = Faults.potential p) : Faults.Policy p n n.faulty := by
  rw [known]
  refine ⟨fun _ mem => (Faults.potential_covers p _ mem).native,fun _ mem => (Faults.potential_covers p _ mem).callback,?_⟩
  intro q mem pc ins _ _ hit
  exact (Faults.potential_covers p _ mem).events ins (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))

private theorem all_uses (known : n.faulty = Faults.potential p) :
    Contracts.roots p n declaredUses needs ⊆ requirements p n.plan := by
  apply (Contracts.all_roots (· ∈ requirements p n.plan)).mpr
  exact fun _ mem => ⟨starts mem,fun _ _ _ _ hit => required known mem hit⟩

theorem Static.procedure (static_ : Static p n.plan) (bodies : Bodies p n.plan)
    (seen : Contexts p n.plan p.procs n.frames) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (known : n.faulty = Faults.potential p) (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions)
    (shares : ∀ i ∈ sharedInputs p n.plan, i ∈ n.shared) (mem : q ∈ p.procs) : Procedure p n q :=
  issued_procedure bodies seen distinct (potential known) (fun _ h => authorized _ (all_uses known h)) (fun i h => shares i (active_contained h)) mem (static_.2.2.2 _ mem)

theorem Static.issued (ok : Static p n.plan) (source : Capabilities.Source p) (known : n.faulty = Faults.potential p) :
    IssuedPolicy p n := by
  obtain ⟨growth,ps,closed,uses_⟩ := ok.1
  obtain ⟨shared,keeps,shares⟩ := ok.2.1
  refine ⟨⟨growth,ps,closed,fun _ h => uses_ _ (all_uses known h)⟩,shares_active ⟨shared,retains keeps,shares⟩,potential known,?_,ok.2.2.2⟩
  rw [known]
  exact source.grants ok.2.2.1

theorem Static.implicit (ok : Static p plan) (source : Capabilities.Source p) (bodies : Bodies p plan) (valid : CallFrame.validates p plan)
    (nominal : ViveProofs.Typing.Nominals p.records) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (entry : Found (p.findProc? root) (fun q => body q)) : ∃ n, Implicit p root plan n := by
  obtain ⟨frames,ctx⟩ := bodies.contexts
  let basis : Notes := {plan,frames,faulty := Faults.potential p}
  exact (Static.issued (n:=basis) ok source rfl).implicit ctx bodies valid nominal distinct entry

end ViveProofs.Typing.Producer

