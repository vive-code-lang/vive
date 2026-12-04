-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.PermissionSource
import ViveProofs.Typing.Producer.LocalContext

/-! At each active call of a selected worker, the context retains the
    same callable header. This includes both branches of a worker group.
    A fault reachable in the selected graph was already covered by the
    producer's larger fault set. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open KeyLower (unhide)
open Requirements (Valid)

namespace PermissionProjection

private theorem arg_eq (c : Context g h code) (called : Mentions code name) :
    (g.callee name).map Proc.args = (h.callee name).map Proc.args := by
  have eq := congrArg (Option.map Proc.args) (c.calls name called).1
  simpa only [Option.map_map,Function.comp_def] using eq

private theorem call_eq (c : Context g h code) (called : Mentions code name) :
    usedBy g (.call name ts args ws) = usedBy h (.call name ts args ws) := by
  have eq := (c.calls name called).1
  simp only [usedBy]
  cases a : g.callee name <;> cases b : h.callee name <;> simp only [a,b,Option.map] at eq <;> first | contradiction | rfl | skip
  rename_i x y
  have params := congrArg Proc.params (Option.some.inj eq)
  change x.params = y.params at params
  have keys := congrArg Proc.keyParams (Option.some.inj eq)
  change x.keyParams = y.keyParams at keys
  have orders := congrArg Proc.orderParams (Option.some.inj eq)
  change x.orderParams = y.orderParams at orders
  simp [params,keys,orders]

theorem uses (c : Context g h code) (at_ : ProcFlow.Visited code pc) (hit : code[pc]? = some (.step op y z)) :
    usedBy g op = usedBy h op := by
  unfold usedBy
  split <;> first | rfl | (solve | simp only [Env.ty,Env.slot,c.slots]) | skip
  exact call_eq (args:=[]) (ws:=[]) c ⟨_,pc,_,_,_,_,at_,hit⟩

private theorem capture (c : Context g h code) : captureDuty g = captureDuty h := by
  have args := congrArg Proc.args c.caller
  change g.caller.args = h.caller.args at args
  funext i s
  simp only [captureDuty,Env.slot,c.slots,args]

private theorem capture_eq (c : Context g h b.code) (eq : unhide a = unhide b) (at_ : ProcFlow.Visited b.code pc) :
    captures g b pc = captures h a pc := by
  have site := congrArg (fun q => Parallel.site q pc) eq
  change Parallel.site a pc = Parallel.site b pc at site
  unfold captures
  rw [site]
  cases hit : Parallel.site b pc with
  | error _ => rfl
  | ok s =>
    obtain ⟨lv,rv,_⟩ := Protocol.arms at_ hit
    obtain ⟨_,_,⟨_,l⟩,⟨_,r,_⟩⟩ := Reference.ParallelReturn.site_calls b pc s hit
    have left := arg_eq c ⟨_,_,_,_,_,_,lv,l⟩
    have right := arg_eq c ⟨_,_,_,_,_,_,rv,r⟩
    simp only [List.flatMap_cons,List.flatMap_nil,left,right,capture c]

theorem requirements (c : Context g h b.code) (eq : unhide a = unhide b)
    (at_ : ProcFlow.Visited b.code pc) (hit : b.code[pc]? = some ins) : needs g n b pc ins = needs h n a pc ins := by
  have unwind := congrArg (fun q => q.unwindAt pc) eq
  change a.unwindAt pc = b.unwindAt pc at unwind
  have duty := capture_eq c eq at_
  have work : ∀ op x y, ins = .step op x y → usedBy g op = usedBy h op := fun _ _ _ e => uses c at_ (e ▸ hit)
  unfold needs
  cases e : ins.faultArgsWith (fun name _ => n.faulty.contains name) <;> simp only [unwind,Env.ty,Env.slot,c.slots]
  all_goals split <;> first | rfl | rw [duty] | rw [work _ _ _ rfl]

theorem Rights.selected (src : Rights p names) (map_ : Selection p g) (targets : Packages.Preparation.Targets g)
    (sub : ∀ x ∈ Std.HashSet.ofList smaller, x ∈ Std.HashSet.ofList names) : Rights g smaller := by
  constructor
  · intro plan b mem v hit
    obtain ⟨a,read_,same⟩ := map_.worker b mem
    have decl := congrArg (fun q : CheckedProc => declaredUses (env g q.decl plan)) same
    change declaredUses (env p a.decl plan) = declaredUses (env g b.decl plan) at decl
    rw [←decl] at hit
    rw [map_.records]
    exact src.declared _ _ (findDecl?_member read_).1 v hit
  · intro plan b mem impl pc op y z visit hit
    obtain ⟨a,read_,same⟩ := map_.worker b mem
    have body_ : body a := (congrArg body same).trans impl
    have code := congrArg CheckedProc.code same
    change a.code = b.code at code
    have copies := src.copies plan a (findDecl?_member read_).1 body_ pc op y z (code.symm ▸ visit) (code.symm ▸ hit)
    have op_ := uses (map_.context (plan:=plan) targets mem impl same) visit hit
    unfold NoScopedCopies
    rw [op_]
    change ∀ t, (.copy,t) ∈ usedBy (env p a.decl plan) op → t.scopedRoots? g.records = none
    rwa [map_.records]
  intro n subset b mem impl pc ins active visit hit pt loc v needed
  obtain ⟨a,read_,same⟩ := map_.worker b mem
  obtain ⟨member,name⟩ := findDecl?_member read_
  have body_ : body a := (congrArg body same).trans impl
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  have ctx := map_.context (plan:=n.plan) targets mem impl same
  rw [requirements ctx same visit hit] at needed
  rw [map_.records]
  exact src.actions n (fun k h => sub k (subset k h)) a member body_ pc ins (name.symm ▸ active)
    (code.symm ▸ visit) (code.symm ▸ hit) pt (ctx.instruction visit hit loc) v needed

theorem Certified.selected (src : Certified p) (workers : Capabilities.Projection p g)
    (map_ : Selection p g) (targets : Packages.Preparation.Targets g) (run : g.faultingProcs = .ok names) :
    Rights g names := by
  obtain ⟨original,reported,rights⟩ := src
  exact rights.selected map_ targets (Protocol.subset workers map_.methods reported run)

theorem Rights.positions (source : Rights g names) (nom : Typing.Nominals.Admitted g.records)
    (sig : Images.Signatures g) (mem : q ∈ g.procs) (impl : body q) :
    PositionPermissions (env g q.decl plan) q.code := by
  let scope_ := env g q.decl plan
  obtain ⟨_,_,closed,allowed⟩ := Requirements.authorizes nom (declaredUses scope_) (source.declared plan _ mem)
  have secure : Protects scope_ := fun _ => closed.protects allowed
  have calls : Headers scope_ := by
    intro name d found
    obtain ⟨target,hit,rfl⟩ := Option.map_eq_some.mp found
    exact sig target (findDecl?_member hit).1 _
  exact ⟨secure,fun pc op y z live hit => decide_eq_true ⟨calls.atOp op,source.copies plan q mem impl pc op y z live hit⟩⟩

theorem Rights.permits {n : Notes} (source : Rights g names) (nom : Typing.Nominals.Admitted g.records)
    (unique : (g.procs.map (·.decl.name)).Nodup) (ctx : Contexts g n.plan g.procs n.frames)
    (local_ : Bodies g n.plan) (subset : ∀ x ∈ n.faulty, x ∈ Std.HashSet.ofList names) :
    Contracts.Authorizes g.records (Contracts.roots g n declaredUses needs) := by
  have seen := Protocol.visits (n:=n) ctx (fun _ m => findDecl?_named unique m)
  apply Requirements.authorizes nom
  apply (Contracts.all_roots (fun (v : Permit) => Valid g.records v.1 v.2)).mpr
  intro q mem
  refine ⟨source.declared _ _ mem,?_⟩
  intro pc ins impl active hit
  obtain ⟨pt,valid⟩ := Bodies.scheduled local_ ctx unique mem impl active hit
  have impl_ : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
  exact source.actions n subset _ mem impl pc ins active (seen _ mem pc impl_ active (Array.getElem?_eq_some_iff.mp hit).1)
    hit pt valid

end PermissionProjection

end ViveProofs.Typing.Producer
