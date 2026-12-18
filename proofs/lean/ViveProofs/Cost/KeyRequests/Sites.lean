-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Permissions
import Vive.Core.Typing.Anchors
import Vive.Core.Check.Declared.Producer
import ViveProofs.Typing.Producer.Operands
import ViveProofs.Packages.Instances

/-! Recover the referent and the structural permission of a physical key operand from the source checker. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Vive.Core.Typing (Signature Representation Env env)
open ViveProofs.Typing.Producer (Qualified)
open Packages.Instances (procedure_iff)

def duty (k : Keys.Kind) := if k == .compareRef then Requirements.Property.order else Requirements.Property.key

theorem uses_duty (k : Keys.Kind) : Uses k (duty k) := by
  unfold duty
  split
  · exact .inr ⟨rfl,beq_iff_eq.mp (by assumption)⟩
  exact .inl rfl

def subject (k : Keys.Kind) (v : Ty) := if k.isBorrowedOp then v.referent else v

theorem required_use (key : keyOperand? (.step op y z) = some (k,i)) (g : Env) :
    (duty k, subject k (g.ty i)) ∈ Vive.Core.Typing.usedBy g op := by
  unfold keyOperand? at key
  split at key <;> cases key <;> rename_i eq <;> cases eq
  all_goals try cases ‹RefRelation›
  all_goals exact List.mem_cons_self

def SourceType (rs : List Record) (ps : List String) (k : Keys.Kind) (v : Ty) :=
  let t := subject k v
  v = (if k.isBorrowedOp then .ref t else t) ∧
    Representation rs ps t ∧ Requirements.Valid rs (duty k) t

private theorem loan {g : Env} (hi : i < g.slots.size) (desc : g.ty i matches .ref _) (sig : Signature g) :
    g.ty i = .ref (g.ty i).referent ∧ Representation g.records g.caller.params (g.ty i).referent := by
  have rep := (sig.declared hi).1
  cases h : g.ty i <;> rw [h] at desc <;> try contradiction
  rw [h] at rep
  exact ⟨rfl,.inr ⟨false,rep⟩⟩

theorem operand {g : Env} (sig : Signature g) (qual : Qualified g op)
    (key : keyOperand? (.step op y z) = some (k,i)) : SourceType g.records g.caller.params k (g.ty i) := by
  have req := required_use key g
  unfold keyOperand? at key
  split at key <;> cases key <;> rename_i eq <;> cases eq
  all_goals rcases qual.resolved with h | bad <;> try contradiction
  all_goals have use_ := qual.immediate.used (by rfl) req
  all_goals
    have hi : i < g.slots.size := by
      first | exact h.2.1 (_,i) (.head _) | exact h.2.1 (_,i) (.tail _ (.head _))
  all_goals try exact ⟨rfl,(sig.declared hi).1.representation,use_⟩
  · have ty := loan hi h.1.2 sig
    exact ⟨ty.1,ty.2,use_⟩
  have ty := loan hi h.1.2.1 sig
  cases ‹RefRelation› <;> exact ⟨ty.1,ty.2,use_⟩

theorem step_ (hit : keyOperand? ins = some x) : ∃ op y z, ins = .step op y z := by
  unfold keyOperand? at hit
  split at hit <;> first | contradiction | exact ⟨_,_,_,rfl⟩

theorem Site.typed (ok : check raw = .ok p) (member : q ∈ p.procs) (site : Site q x) :
    SourceType p.records q.decl.params x.1 (Check.slotAt q.decl x.2).ty := by
  obtain ⟨o,made⟩ := check_bodies ok
  obtain ⟨_,pc,ins,_,read,choose⟩ := site
  obtain ⟨op,y,z,rfl⟩ := step_ choose
  have src := operand (check_signatures ok _ member {}) (ViveProofs.Typing.Producer.produced_operator made member read) choose
  rw [←Check.indexedSlot]
  simpa [env,Env.ty,Env.slot,getElem!_def] using src

theorem SourceType.read {q : CheckedProc} {x : Operand} (ty : SourceType rs ps x.1 (Check.slotAt q.decl x.2).ty) :
    (argument q bs x.1 x.2).isOk := by
  let t := subject x.1 (Check.slotAt q.decl x.2).ty
  have req : Parameter q bs x (x.1,t.subst bs) := by
    refine ⟨rfl,?_⟩
    rw [ty.1]
    split <;> simp [Ty.subst,t]
  rw [(argument_iff ..).mpr req]
  rfl

private theorem selected {q : CheckedProc} (bound : q.LocalBody → ∀ pc, ProcFlow.Visited q.code pc → pc < q.code.size) :
    ∃ ops, operands q = .ok ops := by
  have ok := (CheckedProc.callSites_ok_iff q).mpr bound
  unfold CheckedProc.callSites at ok
  unfold operands CheckedProc.filterMapReachable
  cases h : q.bodyFlow
  · rw [h] at ok; contradiction
  exact ⟨_,rfl⟩

/-- The direct scan is total for every successfully resolved worker, for any actual type tuple. -/
theorem readable (ok : check raw = .ok p) (found : p.instancesFrom entries = .ok all) :
    ∀ ev ∈ all.flatMap (events p), ev.isOk := by
  intro ev mem
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,hit,bounds⟩ := ((Packages.Instances.covers found).resolved _ hi).1
  obtain ⟨ops,read⟩ := selected bounds
  simp only [events,procedure_iff.mpr hit,read] at h
  split at h <;> try contradiction
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ((operands_iff read).mp m).source.typed ok (findDecl?_member hit).1 |>.read

theorem Parameter.type (app : Parameter q bs (k,i) (k,t))
    (ty : SourceType rs ps k (Check.slotAt q.decl i).ty) :
    t = (subject k (Check.slotAt q.decl i).ty).subst bs := by
  have eq := app.2
  rw [ty.1] at eq
  split at eq <;> simpa [Ty.subst] using eq.symm

/-- A monomorphic key site and all of its field types satisfy the planner,
    including when other workers in the selected graph are polymorphic. -/
theorem mono (ok : check raw = .ok p) (found : p.instancesFrom entries = .ok all)
    (keys : ∀ i ∈ all, ∀ q, p.findProc? i.name = some q → ∀ x, Site q x → q.decl.params = []) :
    ∃ out, requests p all = .ok out := by
  apply granted ok (readable ok found)
  rintro ⟨k,t⟩ ⟨i,mem,_,q,hit,⟨kind,slot⟩,use_,rfl,eq⟩
  have use_ := use_.source
  have orig := procedure_iff.mp hit
  have empty := keys _ mem _ orig _ use_
  have s := use_.typed ok (findDecl?_member orig).1
  have sub := Parameter.type ⟨rfl,eq⟩ s
  rw [empty] at s sub
  simp [Ty.subst_empty] at sub
  rw [sub]
  exact ⟨s.2.1,_,uses_duty _,s.2.2⟩

end ViveProofs.Cost.KeyRequests
