-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FloatFamilyProof
import ViveProofs.CoreSyntax.Policy.Families.Inventory
import ViveProofs.CoreSyntax.Policy.Binding.Named

/-! Both concrete instances of the same source family enter the
    actual checked graph. They share one pre-specialization
    binding history and keep its complete argument inventory. -/
namespace ViveProofs.CoreSyntax.Policy.Families
open Vive.Core
open Transport (Ordinary)
open FloatFamilies (Matches lineAtWidth materializedBodies)

def TypedRows (src dst : Proc) (parameter : String) (w : Vive.IEEE.Precision) :=
  src.body.toList.map (lineAtWidth src.params parameter w) = dst.body.toList.map Except.ok

theorem TypedRows.at_index {i : Nat} (h : TypedRows src dst param w) (hit : src.body[i]? = some ln) :
    ∃ row, dst.body[i]? = some row ∧ lineAtWidth src.params param w ln = .ok row := by
  have eq := congrArg (fun xs : List (Result Line) => xs[i]?) h
  simp only [List.getElem?_map,Array.getElem?_toList,hit] at eq
  obtain ⟨row,here,same⟩ := Option.map_eq_some'.mp eq.symm
  exact ⟨row,here,same.symm⟩

theorem retained (ok : lineAtWidth args param w ln = .ok row) :
    row = {ln with resolvedCall := row.resolvedCall} := by
  obtain ⟨_,_,stage⟩ := Result.bind_ok ok
  cases Except.ok.inj stage
  rfl

private theorem formals (ok : Check.floatImplementations scope d = .ok ds) (body : Ordinary d) (mem : q ∈ ds) :
    Ordinary q ∧ ValueInputs.bindings q = ValueInputs.bindings d := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨body,?_⟩
  unfold ValueInputs.bindings
  simp only [List.map_map]
  rfl

structure Width (o : Admission.Origin) (g : Checked) (base : Proc) (param : String) (w : Vive.IEEE.Precision) where
  decl : Proc
  exact_ : Matches base param w decl
  rows : TypedRows base decl param w
  defaults : ValueInputs.bindings decl = ValueInputs.bindings base
  worker : Transport.Published o g decl

structure Pair (src : Program) (g : Checked) (d : Proc) where
  member : d ∈ src.procs
  ctx : Admission.Origin
  issued : ctx.Produces src false {} g
  base : Proc
  link : Binding.Linked d base
  param : String
  params : d.params = [param]
  single : Width ctx g base param .binary32
  double : Width ctx g base param .binary64
  scope : ProcedureScope
  outputs : Check.floatImplementations scope base = .ok [single.decl,double.decl]

def Pair.pick (p : Pair src g d) : (w : Vive.IEEE.Precision) → Width p.ctx g p.base p.param w
  | .binary32 => p.single
  | .binary64 => p.double

theorem pair (ok : Vive.Core.check src = .ok g) (mem : d ∈ src.procs) (normal : d.byteMap = none)
    (ordinary : Ordinary d) (flag : d.floatFamily) : Nonempty (Pair src g d) := by
  obtain ⟨o,compiled,workers⟩ := Transport.checked ok
  obtain ⟨b,run,supplied,_⟩ := compiled.bound
  obtain ⟨trace⟩ := Admission.scope_trace run
  obtain ⟨placed,member,⟨l⟩⟩ := Binding.installed trace mem normal
  have before := congrArg Binding.Profile.family l.profile
  obtain ⟨ws,widened,active⟩ := emitted run trace member (before.trans flag)
  obtain ⟨param,a,c,params,rfl,x,y,ax,cy⟩ := materializedBodies _ _ _ widened
  have make (w) (q) (h : q ∈ [a,c]) (sub_ : Matches placed param w q) (lines : TypedRows placed q param w) :
      ∃ t : Width o g placed param w, t.decl = q := by
    obtain ⟨regular,keep⟩ := formals widened (l.ordinary ordinary) h
    obtain ⟨pub⟩ := workers _ (supplied ▸ active q h) regular
    exact ⟨⟨q,sub_,lines,keep,pub⟩,rfl⟩
  obtain ⟨f,af⟩ := make .binary32 a (by simp) x ax
  obtain ⟨t,ct⟩ := make .binary64 c (by simp) y cy
  have same := congrArg Binding.Profile.params l.profile
  exact ⟨⟨mem,o,compiled,placed,l,param,same.symm.trans params,f,t,b.scope,by rwa [af,ct]⟩⟩

end ViveProofs.CoreSyntax.Policy.Families
