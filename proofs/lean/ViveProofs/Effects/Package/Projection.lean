-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Target
import ViveProofs.Effects.Package.Types

/-! A forwarder removes exactly the bound parameters, in order,
    requalifies the exposed types, and retains its target's effects. -/
namespace ViveProofs.Effects.Package
open Vive.Surface (ParamDecl Decl)
open Vive.Surface.Package
open ViveProofs.Surface.Rewrite (Paired bind_ok pure_ok mapM_spec)

def bound (r : ForwardTarget) (p : ParamDecl) := (r.bindings.toList.map (·.1.text)).contains p.name.text

def available (r : ForwardTarget) (f : Member) := f.params.filter (!bound r ·)

def Argument (s : Scope) (m : Interface) (r : ForwardTarget) (p q : ParamDecl) :=
  ∃ t, Rebased s m r.owner p.type.get! t ∧ q = {p with type := some t}

private def parameter (s : Scope) (m : Interface) (r : ForwardTarget) (p : ParamDecl) : Result ParamDecl := do
  return {p with type := some (← reexported s m r.owner p.type.get!)}

private theorem parameter_iff (ok : Coherent s) : parameter s m r p = .ok q ↔ Argument s m r p q := by
  simp only [parameter,bind_ok,reexported_iff ok,pure_ok,Argument]
  simp only [eq_comm]

structure Projection (s : Scope) (m : Interface) (d : Decl) (r : ForwardTarget) (target out : Member) : Prop where
  name : out.name = d.name
  public : out.public = true
  arguments : Paired (Argument s m r) (available r target) out.params
  result : Rebased s m r.owner target.result out.result
  effects : out.effects = target.effects
  exits : out.exits = #[]

private def gather {α β : Type} (skip : α → Bool) (read : α → Result β) (x : α) (ys : Array β) :
    Result (ForInStep (Array β)) := do
  if skip x then return .yield ys
  return .yield (ys.push (← read x))

private theorem prepended {α β : Type} (skip : α → Bool) (read : α → Result β) (xs : List α) (init : Array β) :
    forIn xs init (gather skip read) = (do
      let ys ← (xs.filter (!skip ·)).mapM read
      return init ++ ys.toArray) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases eq : skip x <;> simp [gather,eq,ih,List.mapM_cons,bind_assoc]

private theorem gathered {α β : Type} (skip : α → Bool) (read : α → Result β) (xs : Array α) :
    forIn xs #[] (gather skip read) = (xs.filter (!skip ·)).mapM read := by
  rw [←Array.forIn_toList,prepended,Array.mapM_eq_mapM_toList,Array.toList_filter]
  simp [←LawfulMonad.bind_pure_comp]

private theorem run (s m d r target) :
    forwardMember s m d r target = (do
      let args ← (available r target).mapM (parameter s m r)
      let ret ← reexported s m r.owner target.result
      return (⟨d.name,true,args,ret,target.effects,#[]⟩ : Member)) := by
  unfold forwardMember available
  rw [←gathered]
  unfold gather bound parameter
  simp only [Std.HashSet.contains_ofList,bind_assoc,pure_bind]

theorem projection_iff (ok : Coherent s) : forwardMember s m d r target = .ok out ↔ Projection s m d r target out := by
  have args (xs ys) : xs.mapM (parameter s m r) = .ok ys ↔ Paired (Argument s m r) xs ys :=
    mapM_spec (fun _ _ _ => parameter_iff ok) _
  rw [run]
  simp only [bind_ok,args,reexported_iff ok,pure_ok]
  constructor
  · rintro ⟨ps,matched,ret,result,rfl⟩; exact ⟨rfl,rfl,matched,result,rfl,rfl⟩
  · rintro ⟨name,pub,ps,ret,eff,exits⟩
    refine ⟨_,ps,_,ret,?_⟩
    cases out; simp_all

theorem Projection.unique (ok : Coherent s) (h : Projection s m d r target f) (b : Projection s m d r target g) : f = g :=
  Except.ok.inj (((projection_iff ok).mpr h).symm.trans ((projection_iff ok).mpr b))

end ViveProofs.Effects.Package
