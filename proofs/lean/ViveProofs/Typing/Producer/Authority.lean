-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Canonical
import ViveProofs.Typing.Declarations

/-! Syntactic structural duties for ordinary procedures. Each
    instruction contributes its local demands. At a possible fault
    every owning type in the frame may require disposal. These
    demands depend only on the declaration and instructions. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

def allNames (p : Checked) := Std.HashSet.ofList (p.procs.map (·.decl.name))

theorem knownName (mem : q ∈ p.procs) : q.decl.name ∈ allNames p := by
  simpa [allNames,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList] using
    List.mem_map_of_mem (f:=fun q : CheckedProc => q.decl.name) mem

private def uses (g : Env) (q : CheckedProc) (pc : Nat) : Instr → List Permit
  | .step .joinStart .. => captures g q pc
  | .step op .. => usedBy g op
  | _ => []

private def release (g : Env) := (List.range g.slots.size).filterMap fun i =>
  if (g.ty i).owns then some (Duty.dispose,g.ty i) else none

def possibleUses (g : Env) (names : Std.HashSet String) (q : CheckedProc) (pc : Nat) (ins : Instr) :=
  let required := uses g q pc ins
  if (ins.faultArgsWith (fun name _ => names.contains name)).isSome then required ++ release g else required

def bodyUses (p : Checked) (plan : CallFrame.Plan) (q : CheckedProc) :=
  let g := env p q.decl plan
  declaredUses g ++ q.code.toList.zipIdx.flatMap (fun (ins,pc) => possibleUses g (allNames p) q pc ins)

def requirements (p : Checked) (plan : CallFrame.Plan) := p.procs.flatMap (bodyUses p plan)

private theorem disposed (ok : Recorded g q pc s) (i : Nat) (held : i ∈ q.unwindAt pc) :
    (Duty.dispose,g.ty i) ∈ release g := by
  have bound := ok.2.2.2.1 i held
  have owners := ok.2.2.2.2 (s.frame[i],i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [bound]))
  have owns := (owners.2.2.mp held).1
  exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (ok.2.1 ▸ bound),by simp [owns]⟩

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
  exact disposed ok i hit

theorem starts (mem : q ∈ p.procs) : declaredUses (env p q.decl plan) ⊆ requirements p plan :=
  fun _ h => List.mem_flatMap.mpr ⟨q,mem,List.mem_append_left _ h⟩

theorem required (names : n.faulty = allNames p) (mem : q ∈ p.procs) (s : Point)
    (ok : Recorded (env p q.decl plan) q pc s) (fetch : q.code[pc]? = some ins) :
    needs (env p q.decl plan) n q pc ins ⊆ requirements p plan := by
  intro v hv
  have got := uses_cover ok hv
  rw [names] at got
  refine List.mem_flatMap.mpr ⟨q,mem,List.mem_append_right _ ?_⟩
  exact List.mem_flatMap.mpr ⟨(ins,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch),got⟩

def Interface (p : Checked) (plan : CallFrame.Plan) (q : CheckedProc) :=
  Signature (env p q.decl plan) ∧ q.decl.requiredReadOnly = [] ∧ q.decl.callback.isNone ∧
    (if body q then 0 < q.code.size else q.code.isEmpty = true) ∧ ∀ i ∈ q.code.toList, repeated i = []

def Static (p : Checked) (plan : CallFrame.Plan) :=
  Contracts.Authorizes p.records (requirements p plan) ∧ protocols p = false ∧ ∀ q ∈ p.procs, Interface p plan q

instance : Decidable (Interface p plan q) := by unfold Interface; infer_instance
instance : Decidable (Static p plan) := by unfold Static; infer_instance

private theorem boundary (interface : Interface p n.plan q) (mem : q ∈ p.procs)
    (known : n.faulty = allNames p) (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions) :
    Boundary (env p q.decl n.plan) n := by
  obtain ⟨sig,readonly,callback,_⟩ := interface
  have called : q.decl.callback = none := Option.isNone_iff_eq_none.mp callback
  refine ⟨sig,fun u v => authorized u (starts mem v),?_,?_,?_⟩
  · simp [env,readonly]
  · exact fun _ => known ▸ knownName mem
  simp [env,called]

private theorem permitted (interface : Interface p n.plan q) (mem : q ∈ p.procs)
    (known : n.faulty = allNames p) (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions)
    (ok : Recorded (env p q.decl n.plan) q pc s) (fetch : q.code[pc]? = some ins) :
    Permitted (env p q.decl n.plan) n q pc ins := by
  have reads := interface.2.2.2.2 ins (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fetch))
  exact ⟨by simp [reads],fun _ => known ▸ knownName mem,fun x hx => authorized x (required known mem s ok fetch hx)⟩

theorem Static.procedure (static_ : Static p n.plan) (bodies : Bodies p n.plan)
    (seen : Contexts p n.plan p.procs n.frames) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (known : n.faulty = allNames p) (authorized : ∀ x ∈ requirements p n.plan, x ∈ n.permissions)
    (mem : q ∈ p.procs) : Procedure p n q := by
  have header_ := static_.2.2 _ mem
  have size := header_.2.2.2.1
  refine ⟨boundary header_ mem known authorized,?_⟩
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
    exact ⟨recorded,_,op,permitted header_ mem known authorized recorded op,ops _ _ _ active op,best.1.next _ _ _ active op⟩
  simpa only [impl,if_false] using size

theorem Static.implicit (ok : Static p plan) (bodies : Bodies p plan) (valid : CallFrame.validates p plan)
    (nominal : ViveProofs.Typing.Nominals p.records) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (entry : Found (p.findProc? root) (fun q => body q)) : ∃ n, Implicit p root plan n := by
  obtain ⟨growth,ps,closed,uses_⟩ := ok.1
  obtain ⟨frames,ctx⟩ := bodies.contexts
  let n : Notes := {plan,frames,faulty := allNames p,permissions := ps}
  refine ⟨n,growth,rfl,ctx,entry,distinct,nominal.distinct,nominal.fields,valid,closed,?_,?_,?_⟩
  · simp [Retains,n]
  · simp [ok.2.1]
  exact fun q mem => Static.procedure (n:=n) ok bodies ctx distinct rfl uses_ mem

end ViveProofs.Typing.Producer
