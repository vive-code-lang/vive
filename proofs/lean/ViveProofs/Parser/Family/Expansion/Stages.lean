-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family
import ViveProofs.Parser.Family.Fragment.Execute
import ViveProofs.Parser.Family.Pass.Determinism

/-! Whole-file expansion combines a unique declaration pass
    with a unique series of fragment trees. The returned text
    and origin array come from the same ordered leaves. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies expandFamilies)
open Vive.Surface.Frame.FamilyPass (Prepared prepare)
open Vive.Surface.Frame.FamilyFragment (execute finish)
open Fragment (Tree Roots leaves packed)
open Vive.Core.Result (bind_ok)

namespace Expansion

structure Trace (path src : String) (deps : DeclarationFamilies) (p : Prepared) (ts : List Tree)
    (codes : Vive.Surface.Frame.Codes := {}) : Prop where
  declarations : Pass.Record path src deps p codes
  fragments : Roots path src p ts

theorem Trace.unique (h : Trace path src deps p ts codes) (k : Trace path src deps q us codes) : p = q ∧ ts = us := by
  have eq := Except.ok.inj ((Pass.prepare_iff.mpr h.declarations).symm.trans (Pass.prepare_iff.mpr k.declarations))
  subst q
  exact ⟨rfl,Fragment.Series.unique h.fragments k.fragments⟩

def result (p : Prepared) (ts : List Tree) :=
  if p.expanded || ts.any Tree.changed then some (packed (leaves ts)) else none

private theorem finish_eq (h : Trace path src deps p ts codes) : finish path p = .ok (result p ts) := by
  have run := (Fragment.execute_iff h.declarations).mpr ⟨ts,h.fragments,rfl⟩
  unfold finish result
  rw [run]
  simp [Fragment.extend,Fragment.initial,Fragment.pack_eq,bind,Except.bind,pure,Except.pure]

theorem Trace.run (h : Trace path src deps p ts codes) : expandFamilies path src deps codes = .ok (result p ts) := by
  rw [expandFamilies,Pass.prepare_iff.mpr h.declarations]
  exact finish_eq h

theorem stages_iff : expandFamilies path src deps codes = .ok out ↔ ∃ p ts, Trace path src deps p ts codes ∧ result p ts = out := by
  constructor
  · intro h
    obtain ⟨p,pre,end_⟩ := bind_ok h
    have first := Pass.prepare_iff.mp pre
    obtain ⟨_,execute_,_⟩ := bind_ok end_
    obtain ⟨ts,roots,_⟩ := (Fragment.execute_iff first).mp execute_
    have t : Trace path src deps p ts codes := ⟨first,roots⟩
    exact ⟨p,ts,t,Except.ok.inj (t.run.symm.trans h)⟩
  · rintro ⟨_,_,t,rfl⟩; exact t.run

def Failure (path text : String) (deps : DeclarationFamilies) (msg : String)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Pass.Refusal path text deps msg codes ∨ ∃ p, Pass.Record path text deps p codes ∧ Fragment.Interrupted path text p msg

private theorem finish_failed : finish path p = .error msg ↔ execute path p = .error msg := by
  simp [finish,Pass.bind_failed,pure,Except.pure]

theorem failure_iff : expandFamilies path text deps codes = .error msg ↔ Failure path text deps msg codes := by
  simp only [expandFamilies,Pass.bind_failed,Pass.refused_iff,Pass.prepare_iff,finish_failed,Failure]
  exact or_congr_right ⟨fun ⟨p,h,x⟩ => ⟨p,h,(Fragment.interrupted_iff h).mp x⟩,
    fun ⟨p,h,x⟩ => ⟨p,h,(Fragment.interrupted_iff h).mpr x⟩⟩

def Changed (src : String) (p : Prepared) :=
  p.expanded ∨ Fragment.Triggered (CoreSyntax.Comments.Masked (Fragment.examined src p)) 1 p.rows.toList

private theorem changed (h : Trace path src deps p ts codes) :
    (p.expanded || ts.any Tree.changed) = true ↔ Changed src p := by
  rw [Bool.or_eq_true,Fragment.Series.changed h.fragments]; rfl

def Generated (path src : String) (deps : DeclarationFamilies) (rows : List ExpandedRow)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  ∃ p ts, Trace path src deps p ts codes ∧ Changed src p ∧ leaves ts = rows

theorem generated_iff : expandFamilies path src deps codes = .ok (some out) ↔
    ∃ rows, Generated path src deps rows codes ∧ packed rows = out := by
  rw [stages_iff]
  constructor
  · rintro ⟨p,ts,t,eq⟩
    unfold result at eq
    split at eq
    · rename_i yes
      exact ⟨_,⟨p,ts,t,(changed t).mp yes,rfl⟩,Option.some.inj eq⟩
    · contradiction
  · rintro ⟨_,⟨p,ts,t,yes,rfl⟩,rfl⟩
    exact ⟨p,ts,t,if_pos ((changed t).mpr yes)⟩

def Plain (path src : String) (deps : DeclarationFamilies)
    (codes : Vive.Surface.Frame.Codes := {}) := ∃ p ts, Trace path src deps p ts codes ∧ ¬Changed src p

theorem plain_iff : expandFamilies path src deps codes = .ok none ↔ Plain path src deps codes := by
  rw [stages_iff]
  constructor
  · rintro ⟨p,ts,t,eq⟩
    unfold result at eq
    split at eq
    · contradiction
    · rename_i no; exact ⟨p,ts,t,mt (changed t).mpr no⟩
  · rintro ⟨p,ts,t,no⟩; exact ⟨p,ts,t,if_neg (mt (changed t).mp no)⟩

end Expansion

end ViveProofs.Parser.Family
