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
  let (i,f) := x
  let s := if f.input then e.read i else e
  if f.sharedReference then s else
    (s.write true i (.value (key pc i true f.success))).write false i (.value (key pc i false f.refusal))

def formal (pc : Nat) (q : Proc) (e : SiteEffects) (x : Nat × Slot) := argument pc e (x.1,describe q x.2)

def number (e : SiteEffects) : Arg → SiteEffects
  | .lit _ => e
  | .reg i => e.read i

def window (e : SiteEffects) (w : CallWindow) := number (number e w.start) w.count

private theorem args_eq {args : List Nat} {q : Proc} (h : args.length = q.args.length) :
    args.zipIdx.map (fun (i,j) => (i,(signature q)[j]!)) = (args.zip q.args).map (fun (i,s) => (i,describe q s)) := by
  apply List.ext_getElem
  · simp [h]
  intro i hi hj
  have bound : i < q.args.length := by simpa [h] using hi
  simp [signature,getElem!_def,describe,bound]

private theorem convert (f : α → β → Id (ForInStep β)) (go : β → α → β)
    (step : ∀ v s, f v s = .yield (go s v)) : forIn (xs : List α) z f = xs.foldl go z := by
  have eq : f = (fun v s => pure (.yield (go s v))) := funext fun v => funext (step v)
  rw [eq,List.forIn_pure_yield_eq_foldl]; rfl

theorem formula (types : calls.get! name = signature q) (arity : args.length = q.args.length) :
    footprint deferred pc (.step (.call name ts args ws) y n) rets clean calls (fun _ => []) =
      ws.foldl window ((args.zip q.args).foldl (formal pc q) (SiteEffects.start (signature q).size)) := by
  simp only [footprint,Id.run,Id.bind_eq,Id.pure_eq,types]
  rw [convert _ window (by
    intro w e
    simp only [List.forIn_cons,List.forIn_nil,Id.bind_eq,Id.pure_eq]
    cases a : w.start <;> cases b : w.count <;> simp [window,a,b,number])]
  let fromIndex := fun (x : Nat × Nat) => (x.1,(signature q)[x.2]!)
  rw [convert _ (fun e x => argument pc e (fromIndex x)) (by
    rintro ⟨i,j⟩ e
    dsimp only [fromIndex,argument]
    simp only [List.forIn_cons,List.forIn_nil,Id.bind_eq,Id.pure_eq]
    cases ((signature q)[j]!).input <;> cases ((signature q)[j]!).sharedReference <;> rfl)]
  rw [←List.foldl_map (f:=fromIndex),show args.zipIdx.map fromIndex = _ from args_eq arity,List.foldl_map]
  rfl

theorem reads (e : SiteEffects) : (formal pc q e (i,s)).reads = if s.live then e.reads.insert i else e.reads := by
  unfold formal argument describe
  dsimp only
  cases s.live <;> cases s.sharedReferenceInput <;> rfl

theorem entries (e : SiteEffects) : changes (formal pc q e (i,s)) (side ok) = if s.sharedReferenceInput then changes e (side ok)
    else (i,Definition.value (key pc i ok (q.liveOnExit ok s))) :: changes e (side ok) := by
  unfold formal argument describe
  dsimp only
  cases s.live <;> cases s.sharedReferenceInput <;> cases ok <;> rfl

theorem unchanged (e : SiteEffects) : changes (window e w) right = changes e right := by
  unfold window
  cases w.start <;> cases w.count <;> cases right <;> rfl

end Calls

end ViveProofs.Optimization.Naming.Availability
