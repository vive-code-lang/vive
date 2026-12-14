-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Frames

/-! The SSA call footprint processes actuals in the order of their matching formals. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
namespace Calls

def side (ok : Bool) : Exit := if ok then .success else .refusal

def describe (q : Proc) (s : Slot) : SSA.Formal :=
  ⟨s.live,q.liveOnExit true s,q.liveOnExit false s,s.sharedReferenceInput⟩

def key (pc i : Nat) (ok live : Bool) := if live then Value.result pc i ok else .vacant

def argument (pc : Nat) (e : SiteEffects) (x : Nat × SSA.Formal) :=
  e.argument pc x.1 x.2 x.2.sharedReference

def formal (pc : Nat) (q : Proc) (e : SiteEffects) (x : Nat × Slot) := argument pc e (x.1,describe q x.2)

private theorem args_eq {args : List Nat} {q : Proc} (h : args.length = q.args.length) :
    args.zipIdx.map (fun (i,j) => (i,(signature q)[j]!)) = (args.zip q.args).map (fun (i,s) => (i,describe q s)) := by
  apply List.ext_getElem
  · simp [h]
  intro i hi hj
  have bound : i < q.args.length := by simpa [h] using hi
  simp [getElem!_def,←Array.getElem?_toList,signature_toList,describe,bound]

theorem formula (types : calls.get! name = signature q) (arity : args.length = q.args.length) :
    footprint deferred pc (.step (.call name ts args ws) y n) rets clean calls (fun _ => []) =
      ws.foldl SiteEffects.window ((args.zip q.args).foldl (formal pc q) (SiteEffects.start (signature q).size)) := by
  simp only [footprint,Vive.Analysis.withMembers,Id.run,Id.bind_eq,Id.pure_eq,types,
    Vive.Analysis.Indexed.foldl,List.contains_nil,Bool.or_false]
  let fromIndex := fun (x : Nat × Nat) => (x.1,(signature q)[x.2]!)
  change ws.foldl _ (args.zipIdx.foldl (fun e x => argument pc e (fromIndex x)) _) = _
  rw [←List.foldl_map (f:=fromIndex),show args.zipIdx.map fromIndex = _ from args_eq arity,List.foldl_map]
  rfl

theorem reads (e : SiteEffects) : (formal pc q e (i,s)).reads = if s.live then e.reads.insert i else e.reads := by
  unfold formal argument SiteEffects.argument describe
  dsimp only
  cases s.live <;> cases s.sharedReferenceInput <;> rfl

theorem entries (e : SiteEffects) : changes (formal pc q e (i,s)) (side ok) = if s.sharedReferenceInput then changes e (side ok)
    else (i,Definition.value (key pc i ok (q.liveOnExit ok s))) :: changes e (side ok) := by
  unfold formal argument SiteEffects.argument describe
  dsimp only
  cases s.live <;> cases s.sharedReferenceInput <;> cases ok <;> rfl

end Calls

end ViveProofs.Optimization.Naming.Availability
