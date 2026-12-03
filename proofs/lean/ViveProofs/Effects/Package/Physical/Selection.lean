-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.External
import ViveProofs.Effects.Package.Physical.Batch

namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Forwarding
open Resolve (Declarations ForwardState forwardedDecl)
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Present (units : Units) (p : String) (d : Decl) := ∃ m, (p,m) ∈ units ∧ d ∈ m.declarations

theorem Batch.installs (batch : Batch s contracts units ds st out) (input_ : Present units p d) :
    Present out p (forwardedDecl st d) := by
  obtain ⟨m,mem,seen⟩ := input_
  rw [batch.installed]
  refine ⟨(install st (p,m)).2,Array.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
  exact Array.mem_map.mpr ⟨d,seen,rfl⟩

theorem request (mem : Present units p d) (target : Target d k) : (d.name.text,k) ∈ requests units := by
  obtain ⟨m,unit,found⟩ := mem
  exact requests_iff.mpr ⟨input p m d,entries_iff.mpr ⟨p,m,unit,d,found,rfl⟩,rfl,target⟩

theorem get! {ds : Declarations} {n : String} (some_ : ds[n]? = some a) : ds.get! n = a := by
  rw [HashMap.get!_eq_getElem!,HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?,some_]
  rfl

theorem Batch.selects (batch : Batch s contracts units ds st out) (mem : Present units p d) (distinct : Unshadowed units d) :
    (ds.get! d.name.text).decl = d := by
  obtain ⟨m,unit,found⟩ := mem
  obtain ⟨a,hit,src⟩ := selected unit found distinct
  rw [Physical.get! (local_kept batch.declarations hit)]
  exact src

theorem Batch.keep (batch : Batch s contracts units ds st out) (chosen : (ds.get! d.name.text).decl = d)
    (src : d.value = .function fn) (body : Forward.Terminal fn) : forwardedDecl st d = d := by
  have stops : Forward.Resolves (.shared contracts) ds d.name.text fn := .direct (by rw [chosen,src]) body
  cases hit : st.resolved[d.name.text]? with
  | none => simp [forwardedDecl,hit]
  | some b =>
    have same := (batch.memo.1 _ _ hit).unique stops
    simp [forwardedDecl,hit,same,←src]

/-- Direct functions remain at their original file and declaration
    on the physical forwarding pass, even if another unit forwards them. -/
theorem terminal (ok : resolveForwards units s contracts = .ok out) (mem : Present units p d) (distinct : Unshadowed units d)
    (src : d.value = .function fn) (body : Forward.Terminal fn) : Present out p d := by
  by_cases none_ : requests units = #[]
  · rw [empty none_] at ok; cases ok; exact mem
  obtain ⟨ds,st,batch⟩ := (nonempty_iff none_).mp ok
  have present := batch.installs mem
  rw [batch.keep (batch.selects mem distinct) src body] at present
  exact present

theorem Stub.signature (stub : Stub s row a) :
    ∃ fn, a.decl.value = .function fn ∧ fn.body = .signature ∧
      fn.effects = some row.1.members[row.2]!.effects ∧ fn.implementationEffects = none := by
  obtain ⟨read,_⟩ := stub
  unfold external at read
  obtain ⟨fn,body,decl⟩ := bind_ok read
  have pair := Implementation.resolved body
  refine ⟨fn,?_,?_,pair.1,pair.2.1⟩
  · rw [←Except.ok.inj decl]
  exact (Except.ok.inj (Implementation.resolved_body body)).symm

def Original (s : Scope) (units : Units) (key : String) (fn : FunctionDecl) :=
  (∃ a, local? units key = some a ∧ a.decl.value = .function fn) ∨
    ∃ row ∈ imports s, local? units key = none ∧ symbol row = key ∧ fn.body = .signature ∧
      fn.effects = some row.1.members[row.2]!.effects ∧ fn.implementationEffects = none

theorem original (load : Forwarding.declarations units s = .ok ds) (found : (ds.get! n).decl.value = .function fn) :
    Original s units n fn := by
  have mem := Resolve.hasFunction found
  have some_ := HashMap.getElem?_eq_some_getElem (h' := mem)
  rw [Physical.get! some_] at found
  rcases provenance load n some_ with hit|⟨fresh,row,listed,name,stub⟩
  · exact .inl ⟨_,hit,found⟩
  obtain ⟨g,val,shape⟩ := stub.signature
  cases DeclValue.function.inj (found.symm.trans val)
  exact .inr ⟨row,listed,fresh,name,shape⟩

end ViveProofs.Effects.Package.Physical
