-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Plan
import ViveProofs.CoreSyntax.File.Walk
import ViveProofs.CoreSyntax.File.Aligned

/-! A walk through the physical document registers logical headers
    and grouped declarations. Every cached entry comes from a plan
    at its key in the original row array. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source.Headers (Context Scope Entry State)
open Vive.Source.Bodies (Interfaces)
open Vive.Source.Rows (all Row Cursor Extent foldM)
open File (Walk Aligned Document CursorAt Agreement)
open Header (bind_iff)

def Event (text : String) (ctx : Context) (r : Row) (s t : State) (skip : Extent) :=
  ∃ scope e, Plan text ctx r s.scope scope e ∧ ({s with scope} : State).register r e = (t,skip)

theorem agreement (text : String) (ctx : Context) : Agreement text ctx.step (Event text ctx) := by
  constructor
  · intro r auth at_ s t skip
    cases s
    simp only [Context.step,Event,bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,plan_iff auth at_]
  · rintro r auth at_ s t skip ⟨scope,entry,plan,done⟩
    cases entry with
    | skip => obtain ⟨_,rfl⟩ := Prod.mk.inj done; rwa [File.no_advance]
    | continued _ => obtain ⟨_,rfl⟩ := Prod.mk.inj done; exact at_.headerSkip auth _
    | hidden _ | logical _ => obtain ⟨_,rfl⟩ := Prod.mk.inj done; exact at_.declarationSkip auth _ _
    | group stop ds =>
      obtain ⟨_,rfl⟩ := Prod.mk.inj done
      exact at_.advance_to (plan.resume at_)

def Collection (text : String) (ctx : Context) (out : State) :=
  ∃ rows stop, Document text rows stop ∧ Walk rows (Event text ctx) 0 ctx.initial out

theorem collect_iff (text : String) (ctx : Context) :
    foldM text ctx.step {} ctx.initial = .ok out ↔ Collection text ctx out := by
  constructor
  · intro run
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    exact ⟨rows,stop,doc,(File.walk_iff doc (agreement ..) .start).mp run⟩
  · rintro ⟨rows,stop,doc,w⟩
    exact (File.walk_iff doc (agreement ..) .start).mpr w

def Written (text : String) (ctx : Context) (n : Nat) (e : Entry) :=
  ∃ row s t, (all text)[n-1]? = some row ∧ row.number = n ∧ Plan text ctx row s t e

structure Recorded (text : String) (ctx : Context) (headers : Vive.Source.Bodies.Headers) (interfaces : Interfaces) : Prop where
  logical : ∀ n h, headers[n]? = some h → Written text ctx n (.logical h)
  groups : ∀ n (stop : Cursor) ds, interfaces[n]? = some (stop.number,⟨stop.byte⟩,ds) → Written text ctx n (.group stop ds)

theorem Recorded.aligned (h : Recorded text ctx hs gs) : Aligned text gs := by
  intro n stop ds hit
  obtain ⟨r,s,t,index,rfl,plan⟩ := h.groups n stop ds hit
  exact plan.resume (File.cursorAt_iff.mpr (.inr ⟨r,index,rfl⟩))

theorem Recorded.empty (text : String) (ctx : Context) : Recorded text ctx {} {} :=
  ⟨by simp, by simp⟩

theorem Recorded.registered (old : Recorded text ctx (s : State).headers s.interfaces)
    (written : Written text ctx r.number e) :
    let t := (s.register r e).1
    Recorded text ctx t.headers t.interfaces := by
  cases e with
  | skip | continued _ | hidden _ => exact old
  | logical h =>
    refine ⟨?_,old.groups⟩
    intro n h' hit
    change (s.headers.insert r.number h)[n]? = some h' at hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i same
      rw [←beq_iff_eq.mp same]; cases hit; exact written
    · exact old.logical _ _ hit
  | group stop ds =>
    refine ⟨old.logical,?_⟩
    intro n last ds' hit
    change (s.interfaces.insert r.number (stop.number,⟨stop.byte⟩,ds))[n]? = some (last.number,⟨last.byte⟩,ds') at hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i same
      rw [←beq_iff_eq.mp same]; cases stop; cases last; cases hit; exact written
    · exact old.groups _ _ _ hit

private theorem fromWalk (w : Walk (all text).toList (Event text ctx) i s t)
    (start : Recorded text ctx s.headers s.interfaces) : Recorded text ctx t.headers t.interfaces := by
  induction w with
  | eof => exact start
  | @next i r a _ _ _ hit step _ ih =>
    obtain ⟨scope,e,plan,eq⟩ := step
    have here := File.lookup (text := text) (i := i) (r := r) (by simpa using hit)
    have written : Written text ctx r.number e := ⟨r,_,_,by simpa [here.1] using hit,rfl,plan⟩
    apply ih
    have update := Recorded.registered (s := {a with scope}) start written
    rw [eq] at update
    exact update

theorem Collection.recorded (h : Collection text ctx out) : Recorded text ctx out.headers out.interfaces := by
  obtain ⟨rows,stop,doc,w⟩ := h
  rw [← doc.all] at w
  exact fromWalk w (Recorded.empty ..)

end ViveProofs.CoreSyntax.Headers
