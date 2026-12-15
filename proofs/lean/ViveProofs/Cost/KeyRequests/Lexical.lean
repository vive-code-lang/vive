-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Sites
import ViveProofs.Packages.Resolution.Operators

/-! A well-formed lexical root selects its complete structural key plan, including hash folding, borrowed wrappers and projected field order. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Packages.Resolution (Authorized CallbackTypes)
open Cost.Specialization (ordinary Discovered)
open Vive.Core.Typing (env)

private theorem primitive (key : keyOperand? (.step op y z) = some x) : Check.OperandScope.delayed op = false := by
  unfold keyOperand? at key
  split at key <;> cases key <;> rename_i eq <;> cases eq <;> rfl

theorem direct_permitted (ok : check raw = .ok p) (cb : CallbackTypes p) (inputs : entries ⊆ ordinary p)
    (chosen : p.instancesFrom entries = .ok all) (site : Direct p all key) : Permitted p.records key := by
  obtain ⟨k,t⟩ := key
  obtain ⟨inst,mem,_,q,read_,⟨kind,slot⟩,use_,rfl,eq⟩ := site
  have use_ := use_.source
  have lookup := Packages.Instances.procedure_iff.mp read_
  have auth := Packages.Resolution.authorized ok cb inputs chosen mem lookup
  have src := use_.typed ok (findDecl?_member lookup).1
  have sub := Parameter.type ⟨rfl,eq⟩ src
  rw [sub]
  refine ⟨src.2.1.substitute (auth.applied.binds lookup),_,uses_duty _,?_⟩
  obtain ⟨body_,pc,ins,live,at_,key_⟩ := use_
  obtain ⟨op,y,z,rfl⟩ := step_ key_
  have used := required_use key_ (env p q.decl {})
  have valid := auth.immediate ok lookup body_ live at_ (primitive key_) used
  simpa only [Packages.Resolution.slot_type] using valid

/-- Once type arguments and requirements come from actual lexical
    callers, every structural recipe is available to the key planner. -/
theorem checked (ok : check raw = .ok p) (cb : CallbackTypes p) (inputs : entries ⊆ ordinary p)
    (chosen : p.instancesFrom entries = .ok all) : ∃ keys, requests p all = .ok keys :=
  granted ok (readable ok chosen) (fun _ h=>direct_permitted ok cb inputs chosen h)

theorem files (src : Vive.Compiler.fromFiles fs = .ok p) (inputs : entries ⊆ ordinary p) :
    ∃ all out, Discovered p entries all ∧ requests p all = .ok out ∧ Receipt p all out := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := (Surface.admit_iff ..).mp src
  obtain ⟨all,discovered⟩ := Specialization.source ok inputs
  obtain ⟨out,keys⟩ := checked ok (Packages.Resolution.lexical_callbacks src) inputs discovered.1
  exact ⟨_,_,discovered,keys,receipt keys⟩

theorem concrete_entry (found : p.findProc? name = some q) (closed : q.decl.params = []) :
    concreteInstances p name = p.instancesFrom [⟨name,[]⟩] := by
  simp only [concreteInstances,discover,Checked.instanceReader,Packages.Instances.procedure_iff.mpr found,
    bind,Except.bind,closed]
  rfl

/-- The public root needs only a declared, nongeneric signature.
    The result accounts for every transitive generic and method call. -/
theorem entry (src : Vive.Compiler.fromFiles fs = .ok p) (found : p.findProc? name = some q) (closed : q.decl.params = []) :
    ∃ all out, concreteInstances p name = .ok all ∧ requests p all = .ok out ∧ Receipt p all out := by
  have key : Packages.Resolution.ClosedInput p ⟨name,[]⟩ := ⟨rfl,_,found,by simp [closed]⟩
  obtain ⟨all,out,ran,plan,proof⟩ := files (entries:=[⟨name,[]⟩]) src (fun _ h => List.mem_singleton.mp h ▸ key.member)
  exact ⟨_,_,(concrete_entry found closed).trans ran.1,plan,proof⟩

end ViveProofs.Cost.KeyRequests
