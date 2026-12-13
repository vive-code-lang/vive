-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Local

/-! Pushing and popping ordinary typed calls inside a pure segment. The suspended slots are parked and replaced by the returned arguments, and the saved capability partition agrees with the ordinary worker stack. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Scheduler (Activation)
open Library.Adapter (Env Template)
variable {p : Checked} {W V I : Type} {env : Library.Adapter.World I W V} {c : Cursor p W V}

def Cursor.call (c : Cursor p W V) (f : ProcRef p) (xs : List Nat) (y n : Nat) : Cursor p W V :=
  ⟨.first f (c.current.slots.gather xs),⟨c.current,xs,y,n⟩ :: c.stack⟩

def Cursor.return_ (c : Cursor p W V) (ok : Bool) : Head p W V :=
  match c.stack with
  | [] => .returned ok c.current.slots
  | a::ks => .active ⟨a.return_ ok c.current.slots,ks⟩

def Scope (c : Cursor p W V) (f : ProcRef p) :=
  f.body.decl.nativeLeaf.isSome = false ∧ Capabilities.callCut c.current.ref_.body c.current.pc f.body.decl = plainCut ∧
    VacantLocals f.body f.body.decl.locals.length

instance : Decidable (Scope c f) := by unfold Scope; infer_instance

theorem tick_call {f : ProcRef p} (site : c.code = some (.step (.call f.val ts xs []) y n))
    (scope : Scope c f) : Leads env c (.active (c.call f xs y n)) 1 := by
  intro x a ok
  have here := Cursor.instruction site ok
  refine ⟨a,rfl,by unfold ordinary gate; rw [here]; rfl,?_⟩
  intro cfg w mem
  obtain ⟨b,s,kept,rfl⟩ := ok
  obtain ⟨bs,v,eq,written⟩ := enterCall (cfg := cfg) (policy := (env x).policy) (banks := b)
    (saved := s) (w := w) (stack := c.stack.map (·.frame (env x))) site
    (prepare_empty ((env x).slots c.current.slots) xs) f.resolve scope.1 scope.2.1
  refine ⟨_,v,eq,written.trans mem,_,rfl,bs,_,.more (bs := b) (tail_ := c.current.ref_.body.decl.body[c.current.pc]!.tailCall) kept,?_⟩
  simp only [Cursor.actual,Cursor.call,Point.entry scope.2.2,(env x).args]
  rfl

theorem tick_return (site : c.code = some (.ret tag)) : Leads env c (c.return_ tag) 1 := by
  intro x a ok
  have here := Cursor.instruction site ok
  refine ⟨a,rfl,by unfold ordinary gate; rw [here]; rfl,?_⟩
  intro cfg w mem
  rcases c with ⟨pt,stack⟩
  obtain ⟨b,s,kept,rfl⟩ := ok
  cases kept with
  | nil =>
    refine ⟨.returned (.returned tag ((env x).slots pt.slots)) noGrants b,w,?_,mem,b,rfl⟩
    simp [Scheduler.active,Scheduler.advanceFrame,hit here,Machine.advance,here,bind,Except.bind,pure,Except.pure]
    rfl
  | @more ks ss bs tail f prior =>
    obtain ⟨banks,tick⟩ := ordinaryReturn (cfg := cfg) (p := p) (w := w) (policy := (env x).policy)
      (slots := (env x).slots pt.slots) (parent := f.origin.ref_.body) (i := f.origin.pc)
      (parked := (f.frame (env x)).caller.slots) (xs := f.args) (y := f.yes) (n := f.no)
      (stack := ks.map (·.frame (env x))) (banks := b) (saved := ss) (ret := bs) (tail := tail) site
    refine ⟨_,_,tick,mem,_,rfl,banks,ss,prior,?_⟩
    simp [Cursor.actual,f.restored,restoreParents]

end Vive.Core.Reference.Interleaving.Segments
