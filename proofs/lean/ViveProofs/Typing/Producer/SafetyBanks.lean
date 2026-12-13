-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyScalar
import ViveProofs.Typing.Producer.SafetyAdmission

/-! Transfer a bank forwarding plan from admission to a concrete
    execution graph. The selected graph can have unrelated methods.
    Each actual forwarding edge resolves by its original name. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open KeyLower BankEffects
open ProcFlow (Visited)

private theorem preparing {p s : Checked} (made : AdmissionInstances.prepare p xs src = .ok (s,visits,ys)) :
    s.methods = p.methods := by
  unfold AdmissionInstances.prepare at made
  dsimp only at made
  split at made
  · cases made; rfl
  simp only [pure_bind] at made
  obtain ⟨more,_,next_⟩ := Result.bind_ok made
  cases h : more.unzip
  rw [h] at next_
  cases next_
  rfl

theorem methods (stage : Admission.Safety unit s visits) : s.methods = unit.checked.methods := by
  obtain ⟨_,_,choices⟩ := stage
  split at choices
  · obtain ⟨_,made⟩ := choices
    exact preparing made
  rw [choices.1]

def ViewTarget (g : Checked) (pos : Input) := ViewInput g pos ∧ g.methods.lookup pos.1 = none
noncomputable instance : Decidable (ViewTarget g k) := Classical.propDecidable _

theorem target_view (keep : sourceGraph? p all = .ok (some g)) (pos : ViewInput p i)
    (direct : g.methods.lookup i.1 = none ∧ (g.findProc? i.1).isSome) : ViewTarget g i := by
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp direct.2
  obtain ⟨mem,name⟩ := findDecl?_member hit
  have raw := (Packages.WorkerLookup.reused keep).2 q mem
  rw [name] at raw
  obtain ⟨r,found,a⟩ := pos
  cases Option.some.inj (found.symm.trans raw)
  exact ⟨⟨q,hit,a⟩,direct.1⟩

private theorem follows (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g))
    (targets : Packages.Preparation.Targets g) (member : q ∈ g.procs) (impl : q.LocalBody)
    (live : Visited q.code pc) (hit : q.code[pc]? = some ins)
    (slot : q.decl.args[i]? = some s) (ty : s.ty.isView) (fwd : child ∈ forwards i ins) : ViewTarget g child := by
  obtain ⟨_,made⟩ := check_bodies src
  have old := ((sourceGraph_workers keep).2.2 q member).1
  have descriptor := carries made _ old _ _ slot ty _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)) _ fwd
  obtain ⟨ts,_,_,_,_,rfl⟩ := SharedProjection.invoked (.inr ⟨i,fwd⟩)
  exact target_view keep descriptor (targets _ member impl child.1 ts ⟨pc,_,_,_,_,live,hit⟩)

private noncomputable def positions (g : Checked) (seen : BankEffects.Seen) : Shared :=
  .ofList ((seen.toList.map key).filter (fun k => decide (ViewTarget g k)))

private theorem relevant {pos : Input} : pos ∈ positions g seen ↔ (∃ k ∈ seen, key k = pos) ∧ ViewTarget g pos := by
  simp [positions,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

theorem bank {n : Notes} (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g))
    (align : Matches g s) (targets : Packages.Preparation.Targets g) (same : s.methods = g.methods)
    (shapes : ∀ b ∈ g.procs, CodeShape b) (vis : Requirements.Visits g n)
    (read : BankEffects.Plan s seed) (loan : ViewTarget g (key seed)) :
    ∃ used, key seed ∈ used ∧ Typing.Retains g n.active used := by
  obtain ⟨seen,covered,plan⟩ := read
  refine ⟨positions g seen,relevant.mpr ⟨⟨seed,covered,rfl⟩,loan⟩,?_⟩
  intro pos m
  obtain ⟨⟨⟨inst,i⟩,k,rfl⟩,⟨q,found,slot,arg,ty⟩,fixed⟩ := relevant.mp (show pos ∈ positions g seen by simpa using m)
  change g.methods.lookup inst.name = none at fixed
  obtain ⟨mem,name⟩ := findDecl?_member found
  have bound := (List.getElem?_eq_some_iff.mp arg).1
  obtain ⟨r,hit,fr⟩ := align q mem
  rw [name] at hit
  have chosen : s.methods.select inst = .ok inst := by simp [MethodTable.select,same,fixed,pure,Except.pure]
  obtain ⟨kids,run,inside⟩ := plan _ k
  have size : i < r.decl.args.length := by rw [←fr.decl]; exact bound
  obtain ⟨clear,items,ran,ready⟩ := forwarding_selected chosen hit size run
  have provider : ProviderKeeps r.decl i slot := bank_provider clear ty
  rw [←fr.decl] at provider
  refine ⟨q,found,slot,arg,provider,?_⟩
  rintro ⟨ins,pc⟩ loc active
  rw [←name] at active
  have fetch : q.code[pc]? = some ins := by simpa using List.mem_zipIdx_iff_getElem?.mp loc
  have local_ := SharedProjection.local_ (shapes _ mem) fetch
  have visit := vis q mem pc local_ active (Array.getElem?_eq_some_iff.mp fetch).1
  obtain ⟨view,_,at_⟩ := fr.scan pc ins visit fetch
  have impl : r.LocalBody := by unfold CheckedProc.LocalBody; rw [←fr.decl]; exact local_
  have stated : (view.instruction ins,pc) ∈ items := (CheckedProc.reachable_iff ran).mpr ⟨impl,fr.visit visit,at_⟩
  obtain ⟨place_,forward_⟩ := ready _ stated
  have ok : Vive.Core.Typing.Keeps r.decl i slot.ty (view.instruction ins) := bank_keeps ty size place_
  rw [Vive.Core.Typing.Allocation.keeps_iff,←fr.decl] at ok
  refine ⟨ok,fun child c => ?_⟩
  have asked : child ∈ forwards i (view.instruction ins) := by rwa [Vive.Core.Typing.Allocation.forwards_eq]
  obtain ⟨target,edge,mapped⟩ := List.mem_map.mp (forward_ asked)
  exact relevant.mpr ⟨⟨target,inside _ edge,mapped⟩,follows src keep targets mem local_ visit fetch arg ty c⟩

end ViveProofs.Typing.Producer.SafetyAgreement
