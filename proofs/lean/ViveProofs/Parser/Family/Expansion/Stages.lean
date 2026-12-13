-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family
import ViveProofs.Parser.Family.Fragment.Blocks
import ViveProofs.Parser.Family.Fragment.Placement
import ViveProofs.Parser.Family.Pass.Determinism
import ViveProofs.Parser.Family.Pass.Refusal

/-! Whole-file expansion combines a unique declaration pass
    with a unique series of fragment trees. The returned text
    and origin array come from the same placement of leaves. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow TemplateScope expandFamilies)
open Vive.Surface.Frame.FamilyPass (Prepared prepare)
open Vive.Surface.Frame.FamilyFragment (finish)
open Fragment (Tree Roots leaves packed)
open Vive.Core.Result (bind_ok)

namespace Expansion

structure Trace (path src : String) (deps : TemplateScope) (p : Prepared) (ts : List Tree)
    (codes : Vive.Surface.Frame.Codes := {}) : Prop where
  declarations : Pass.Record path src deps p codes
  fragments : Roots path src p ts

theorem Trace.unique (h : Trace path src deps p ts codes) (k : Trace path src deps q us codes) : p = q ∧ ts = us := by
  have eq := Except.ok.inj ((Pass.prepare_iff.mpr h.declarations).symm.trans (Pass.prepare_iff.mpr k.declarations))
  subst q
  exact ⟨rfl,Fragment.Series.unique h.fragments k.fragments⟩

open Vive.Surface.Frame.FamilyFragment.Body (place render closes followed)

def result (path : String) (p : Prepared) (ts : List Tree) :
    Except String (Option Vive.Surface.Frame.Expansion) :=
  if p.expanded || ts.any Tree.changed then do
    let order ← place path (leaves ts).toArray (Fragment.blocks p ts)
    return some (packed (render (leaves ts).toArray order).toList)
  else .ok none

private theorem finish_eq (h : Trace path src deps p ts codes) : finish path p = result path p ts := by
  have run := (Fragment.read_iff h.declarations).mpr ⟨ts,h.fragments,rfl⟩
  unfold finish result
  simp only [Fragment.extend, Fragment.initial, Array.empty_append] at run
  rw [run]
  cases p.expanded || ts.any Tree.changed <;>
    simp [Fragment.extend,Fragment.initial,Fragment.pack_eq,bind,Except.bind,pure,Except.pure]

theorem Trace.run (h : Trace path src deps p ts codes) : expandFamilies path src deps codes = result path p ts := by
  rw [expandFamilies,Pass.prepare_iff.mpr h.declarations]
  exact finish_eq h

/-- Without a splice or a continued header, both text and column maps
    are the original ordered leaves, even in a file importing blocks. -/
theorem Trace.ordinary (h : Trace path src deps p ts codes) (plain : Fragment.Ordinary ts)
    (done : followed (leaves ts).toArray = false) :
    expandFamilies path src deps codes =
      .ok (if p.expanded || ts.any Tree.changed then some (packed (leaves ts)) else none) := by
  rw [h.run,result,plain.blocks]
  split <;> simp [place,render,done,bind,Except.bind,pure,Except.pure]

/-- When an instantiation supplies the last declaration's body, every
    authored leaf still appears in order with its original source map. -/
theorem Trace.unspliced (h : Trace path src deps p ts codes) (plain : Fragment.Ordinary ts)
    (accepted : expandFamilies path src deps codes = .ok (some out)) :
    ∃ rows : List ExpandedRow, packed rows = out ∧ rows.Perm (leaves ts) ∧
      rows.filter (!closes ·) = (leaves ts).filter (!closes ·) := by
  rw [h.run,result,plain.blocks] at accepted
  split at accepted
  · obtain ⟨_,placed,hit⟩ := bind_ok accepted
    refine ⟨_,Option.some.inj (Except.ok.inj hit),?_⟩
    simpa using Fragment.unspliced placed
  · cases accepted

/-- The placed rows use every numbered leaf of the block tree
    with exactly its original multiplicity. -/
theorem Trace.spliced (h : Trace path src deps p ts codes) (recorded : Fragment.blocks p ts = some tree)
    (accepted : expandFamilies path src deps codes = .ok (some out)) :
    ∃ items, packed (render (leaves ts).toArray (some items)).toList = out ∧
      (Fragment.positions items).Perm (Fragment.ordinals tree.toList) := by
  rw [h.run,result,recorded] at accepted
  split at accepted
  · obtain ⟨_,placed,hit⟩ := bind_ok accepted
    obtain ⟨items,rfl,covered⟩ := Fragment.placed placed
    exact ⟨items,Option.some.inj (Except.ok.inj hit),covered⟩
  · cases accepted

theorem stages_iff : expandFamilies path src deps codes = .ok out ↔
    ∃ p ts, Trace path src deps p ts codes ∧ result path p ts = .ok out := by
  constructor
  · intro h
    obtain ⟨p,pre,end_⟩ := bind_ok h
    have first := Pass.prepare_iff.mp pre
    obtain ⟨_,collected,_⟩ := bind_ok end_
    obtain ⟨ts,roots,_⟩ := (Fragment.read_iff first).mp collected
    have t : Trace path src deps p ts codes := ⟨first,roots⟩
    exact ⟨p,ts,t,t.run.symm.trans h⟩
  · rintro ⟨_,_,t,done⟩; exact t.run.trans done

def Failure (path text : String) (deps : TemplateScope) (msg : String)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Pass.Refusal path text deps msg codes ∨
    (∃ p, Pass.Record path text deps p codes ∧ Fragment.Interrupted path text p msg) ∨
    ∃ p ts, Trace path text deps p ts codes ∧ result path p ts = .error msg

theorem failure_iff : expandFamilies path text deps codes = .error msg ↔ Failure path text deps msg codes := by
  rw [expandFamilies,Pass.bind_failed,Pass.refused_iff,Failure]
  apply or_congr_right
  constructor
  · rintro ⟨p,pre,end_⟩
    have h := Pass.prepare_iff.mp pre
    rcases Pass.bind_failed.mp end_ with rejected|⟨_,ok,_⟩
    · exact .inl ⟨p,h,(Fragment.read_failed h).mp rejected⟩
    · obtain ⟨ts,roots,_⟩ := (Fragment.read_iff h).mp ok
      have t : Trace path text deps p ts codes := ⟨h,roots⟩
      exact .inr ⟨p,ts,t,(finish_eq t).symm.trans end_⟩
  · rintro (⟨p,h,err⟩ | ⟨p,_,t,err⟩)
    · exact ⟨p,Pass.prepare_iff.mpr h,Pass.bind_failed.mpr (.inl ((Fragment.read_failed h).mpr err))⟩
    · exact ⟨p,Pass.prepare_iff.mpr t.declarations,(finish_eq t).trans err⟩

def Changed (src : String) (p : Prepared) :=
  p.expanded ∨ Fragment.Triggered (Fragment.Protected src p) 1 p.rows.toList

private theorem changed (h : Trace path src deps p ts codes) :
    (p.expanded || ts.any Tree.changed) = true ↔ Changed src p := by
  rw [Bool.or_eq_true,Fragment.Series.changed h.fragments]; rfl

def Generated (path src : String) (deps : TemplateScope) (rows : List ExpandedRow)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  ∃ p ts, Trace path src deps p ts codes ∧ Changed src p ∧ ∃ order,
    place path (leaves ts).toArray (Fragment.blocks p ts) = .ok order ∧ (render (leaves ts).toArray order).toList = rows

theorem generated_iff : expandFamilies path src deps codes = .ok (some out) ↔
    ∃ rows, Generated path src deps rows codes ∧ packed rows = out := by
  rw [stages_iff]
  constructor
  · rintro ⟨p,ts,t,eq⟩
    unfold result at eq
    split at eq
    · rename_i yes
      obtain ⟨order,placed,hit⟩ := bind_ok eq
      exact ⟨_,⟨p,ts,t,(changed t).mp yes,order,placed,rfl⟩,Option.some.inj (Except.ok.inj hit)⟩
    · cases eq
  · rintro ⟨_,⟨p,ts,t,yes,order,placed,rfl⟩,rfl⟩
    refine ⟨p,ts,t,?_⟩
    rw [result,if_pos ((changed t).mpr yes),placed]
    rfl

def Plain (path src : String) (deps : TemplateScope)
    (codes : Vive.Surface.Frame.Codes := {}) := ∃ p ts, Trace path src deps p ts codes ∧ ¬Changed src p

theorem plain_iff : expandFamilies path src deps codes = .ok none ↔ Plain path src deps codes := by
  rw [stages_iff]
  constructor
  · rintro ⟨p,ts,t,eq⟩
    unfold result at eq
    split at eq
    · obtain ⟨_,_,hit⟩ := bind_ok eq; cases hit
    · rename_i no; exact ⟨p,ts,t,mt (changed t).mpr no⟩
  · rintro ⟨p,ts,t,no⟩; exact ⟨p,ts,t,if_neg (mt (changed t).mp no)⟩

end Expansion

end ViveProofs.Parser.Family
