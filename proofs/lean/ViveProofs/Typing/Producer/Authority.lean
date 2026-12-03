-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Canonical
import ViveProofs.Typing.Producer.Grants
import ViveProofs.Typing.Declarations

/-! Syntactic structural duties for ordinary procedures. A potential
    fault releases owning slots except the actuals passed to the
    faulting call. Repeated and guarded inputs require read-only
    forwarding through all procedures that receive them. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

private def uses (g : Env) (q : CheckedProc) (pc : Nat) : Instr → List Permit
  | .step .joinStart .. => captures g q pc
  | .step op .. => usedBy g op
  | _ => []

private def release (g : Env) (passed : List Nat) := (List.range g.slots.size).filterMap fun i =>
  if (g.ty i).owns && !passed.contains i then some (Duty.dispose,g.ty i) else none

def possibleUses (g : Env) (names : Std.HashSet String) (q : CheckedProc) (pc : Nat) (ins : Instr) :=
  let required := uses g q pc ins
  match ins.faultArgsWith (fun name _ => names.contains name) with
  | none => required
  | some passed => required ++ release g passed

private def bodyUses (p : Checked) (plan : CallFrame.Plan) (names : Faults.Set) (q : CheckedProc) :=
  let g := env p q.decl plan
  declaredUses g ++ q.code.toList.zipIdx.flatMap (fun (ins,pc) => possibleUses g names q pc ins)

def requirements (p : Checked) (plan : CallFrame.Plan) :=
  p.procs.flatMap (bodyUses p plan (Faults.potential p))

private theorem disposed (ok : Recorded g q pc s) (i : Nat) (held : i ∈ q.unwindAt pc) (own : passed.contains i = false) :
    (Duty.dispose,g.ty i) ∈ release g passed := by
  have bound := ok.2.2.2.1 i held
  have owners := ok.2.2.2.2 (s.frame[i],i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [bound]))
  have owns := (owners.2.2.mp held).1
  exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (ok.2.1 ▸ bound),by simp only [owns,own,Bool.not_false,Bool.true_and,if_true]⟩

private theorem uses_cover (ok : Recorded g q pc s) : needs g n q pc ins ⊆ possibleUses g n.faulty q pc ins := by
  unfold needs possibleUses
  cases ins.faultArgsWith (fun x _ => n.faulty.contains x)
  · exact fun _ h => h
  intro v h
  rcases List.mem_append.mp h with local_ | owned
  · exact List.mem_append_left _ local_
  apply List.mem_append_right
  obtain ⟨i,hit,got⟩ := List.mem_filterMap.mp owned
  split at got <;> try contradiction
  cases Option.some.inj got
  exact disposed ok i hit (Bool.eq_false_iff.mpr (by assumption))

theorem starts (mem : q ∈ p.procs) : declaredUses (env p q.decl plan) ⊆ requirements p plan :=
  fun _ h => List.mem_flatMap.mpr ⟨q,mem,List.mem_append_left _ h⟩

theorem required (names : n.faulty = Faults.potential p) (mem : q ∈ p.procs) (s : Point)
    (ok : Recorded (env p q.decl plan) q pc s) (fetch : q.code[pc]? = some ins) :
    needs (env p q.decl plan) n q pc ins ⊆ requirements p plan := by
  intro v hv
  have got := uses_cover ok hv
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
  Signature g ∧ (∀ i ∈ q.decl.requiredReadOnly, Found q.decl.args[i]? fun s => s.live) ∧
    (∀ cb ∈ q.decl.callback.toList, Found (g.callee cb.1) fun target => cb.2.length = target.params.length) ∧
    (if body q then 0 < q.code.size else q.code.isEmpty = true)

def Static (p : Checked) (plan : CallFrame.Plan) :=
  Contracts.Authorizes p.records (requirements p plan) ∧ Sharing p plan ∧ Capabilities.Supported p ∧
    ∀ q ∈ p.procs, Interface p plan q

instance : Decidable (Interface p plan q) := by unfold Interface; infer_instance
instance : Decidable (Static p plan) := by unfold Static; infer_instance

private theorem instruction_uses (mem : q ∈ p.procs) {pc : Nat} (hit : q.code[pc]? = some (.step op y n)) :
    usedBy (env p q.decl plan) op ⊆ requirements p plan := by
  let g := env p q.decl plan
  intro v hv
  have used : v ∈ uses g q pc (.step op y n) := by cases op <;> first | exact hv | contradiction
  refine List.mem_flatMap.mpr ⟨q,mem,List.mem_append_right _ ?_⟩
  refine List.mem_flatMap.mpr ⟨(.step op y n,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit),?_⟩
  change v ∈ possibleUses g (Faults.potential p) q pc (.step op y n)
  dsimp only [possibleUses]
  split <;> first | exact used | exact List.mem_append_left _ used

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
  refine ⟨secure,fun pc op y n hit => decide_eq_true ?_⟩
  exact ⟨headers.atOp op,closed.noScopedCopies (fun _ h => allowed _ (instruction_uses mem hit h))⟩

private theorem boundary (interface : Interface p n.plan q) (mem : q ∈ p.procs)
    (known : n.faulty = Faults.potential p) (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions)
    (shares : ∀ i ∈ sharedInputs p n.plan, i ∈ n.shared) :
    Boundary (env p q.decl n.plan) n := by
  obtain ⟨sig,readonly,callback,_⟩ := interface
  have names : Faults.Covers n.faulty q := known ▸ Faults.potential_covers p q mem
  refine ⟨sig,fun u v => authorized u (starts mem v),?_,names.linked,?_⟩
  · intro i hi
    obtain ⟨slot,found,live⟩ := readonly i hi
    have aliases := Contracts.guarded_iff.mp (fun a h => shares a (guarded mem h))
    exact ⟨slot,found,live,aliases i hi slot found⟩
  intro cb h
  obtain ⟨target,found,arity⟩ := callback cb h
  exact ⟨target,found,arity,names.callback cb h⟩

private theorem permitted (mem : q ∈ p.procs) (known : n.faulty = Faults.potential p)
    (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions) (shares : ∀ i ∈ sharedInputs p n.plan, i ∈ n.shared)
    (ok : Recorded (env p q.decl n.plan) q pc s) (fetch : q.code[pc]? = some ins) :
    Permitted (env p q.decl n.plan) n q pc ins := by
  have names : Faults.Covers n.faulty q := known ▸ Faults.potential_covers p q mem
  have site := Array.mem_toList_iff.mpr (Array.mem_of_getElem? fetch)
  exact ⟨fun i h => shares i (aliased mem site h),names.events ins site,fun x hx => authorized x (required known mem s ok fetch hx)⟩

theorem Static.procedure (static_ : Static p n.plan) (bodies : Bodies p n.plan)
    (seen : Contexts p n.plan p.procs n.frames) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (known : n.faulty = Faults.potential p) (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions)
    (shares : ∀ i ∈ sharedInputs p n.plan, i ∈ n.shared) (mem : q ∈ p.procs) : Procedure p n q := by
  have header_ := static_.2.2.2 _ mem
  have size := header_.2.2.2
  refine ⟨boundary header_ mem known authorized shares,?_⟩
  by_cases impl : body q
  · simp only [impl,if_true] at size ⊢
    obtain ⟨t,lookup,rows,ops⟩ := bodies.installed seen distinct mem impl
    have at_ : n.point q.decl.name = Flow.lookup t := by
      funext i
      simp [Notes.point,lookup,Flow.lookup]
    have best := rows.principal
    rw [←at_] at rows best ops
    refine ⟨size,best.1.entry size,?_⟩
    intro pc hi pt active
    have recorded := rows.row hi active
    have op := getElem?_pos q.code pc hi
    exact ⟨recorded,_,op,permitted mem known authorized shares recorded op,ops _ _ _ active op,best.1.next _ _ _ active op⟩
  simpa only [impl,if_false] using size

theorem Static.implicit (ok : Static p plan) (source : Capabilities.Source p) (bodies : Bodies p plan) (valid : CallFrame.validates p plan)
    (nominal : ViveProofs.Typing.Nominals p.records) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (entry : Found (p.findProc? root) (fun q => body q)) : ∃ n, Implicit p root plan n := by
  obtain ⟨growth,ps,closed,uses_⟩ := ok.1
  obtain ⟨shared,keeps,shares⟩ := ok.2.1
  obtain ⟨frames,ctx⟩ := bodies.contexts
  let faulty := Faults.potential p
  let n : Notes := {plan,frames,shared,faulty,permissions := ps,grants := Authority.all p faulty}
  refine ⟨n,growth,rfl,ctx,entry,distinct,nominal.distinct,nominal.fields,valid,closed,?_,?_,?_⟩
  · exact retains keeps
  · intro on q mem
    exact Authority.supplied on distinct mem (source.grants ok.2.2.1 on q mem)
  exact fun q mem => Static.procedure (n:=n) ok bodies ctx distinct rfl uses_ shares mem

end ViveProofs.Typing.Producer
