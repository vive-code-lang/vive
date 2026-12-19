-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Check.CallTyping.Access
import Vive.Core.Check.Sharing.BankRead
import Vive.Core.Check.Names

/-! A view descriptor can be shared when every
    forwarding path preserves that bank at the active sites. -/
namespace Vive.Core

private theorem formed_no_view (h : Typing.Formed lookup params mode t) : t.isView = false := by
  cases h <;> rfl

private theorem view_argument {ty : Ty} {ps : List String} (forms : ∀ t ∈ ts, Typing.Formed lookup params false t)
    (resolved : (ty.subst (ps.zip ts)).isView) : ty.isView := by
  cases ty <;> simp only [Ty.subst] at resolved <;> first | contradiction | rfl | skip
  rename_i n
  cases h : (ps.zip ts).lookup n with
  | none => rw [h] at resolved; contradiction
  | some t =>
    have member : (n,t) ∈ ps.zip ts := by
      obtain ⟨_,_,e,_⟩ := List.lookup_eq_some_iff.mp h
      rw [e]
      simp
    have bad := formed_no_view (forms _ (List.of_mem_zip member).2)
    change t.isView = false at bad
    rw [h] at resolved
    change t.isView at resolved
    rw [bad] at resolved
    contradiction

theorem Typing.Application.formal_view (app : Application g q ts args ws)
    (pos : (slot,index) ∈ args.zipIdx) (ty : (g.ty slot).isView) :
    ∃ s, q.args[index]? = some s ∧ s.ty.isView := by
  obtain ⟨_,len,validTypes,_,_,_,paired,_⟩ := app
  have at_ : args[index]? = some slot := List.mem_zipIdx_iff_getElem?.mp pos
  have valid := (List.getElem?_eq_some_iff.mp at_).1
  let s := q.args[index]'(by omega)
  have here : q.args[index]? = some s := getElem?_pos q.args index (by omega)
  have entry : ((slot,s),index) ∈ (args.zip q.args).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp [List.zip,List.getElem?_zipWith,at_,here]
  let t := s.ty.subst (q.params.zip ts)
  have fit : WindowActual.mk slot t (ws.find? (·.position == index)) ∈ actuals q ts args ws := by
    refine List.mem_map.mpr ⟨_,entry,?_⟩
    rfl
  refine ⟨s,here,view_argument validTypes (ps:=q.params) ?_⟩
  change t.isView
  rcases (paired _ fit).1 with agree | borrow
  · change g.ty slot = t at agree
    exact agree ▸ ty
  exact Ty.window_view (Ty.lends_windows borrow).2

namespace BankEffects
open Analysis.Reachable

/-- The position belongs to a set closed under bank forwarding. -/
def Plan (p : Checked) (seed : Formal) :=
  ∃ seen, seed ∈ seen ∧ Closed (forwarding p.methods (index p.proceduresByName)) seen

theorem Inspected.closed (h : Inspected p seen) : Closed (forwarding p.methods (index p.proceduresByName)) seen := by
  induction h with
  | empty => simp [Closed]
  | extend _ run ih => exact (extendFromRoots_closed ih run).1

open Typing

def ViewInput (p : Checked) (k : Input) :=
  Found (p.findProc? k.1) fun q => Found q.decl.args[k.2]? fun s => s.ty.isView

instance : Decidable (ViewInput p k) := by unfold ViewInput; infer_instance

def Reached (p : Checked) (on : String → Nat → Bool) :=
  ∀ q ∈ p.procs, ∀ sites, q.reachable = .ok sites →
    ∀ loc ∈ q.code.toList.zipIdx, on q.decl.name loc.2 → loc ∈ sites

def ForwardsViews (p : Checked) :=
  ∀ q ∈ p.procs, ∀ i s, q.decl.args[i]? = some s → s.ty.isView →
    ∀ ins ∈ q.code.toList, ∀ child ∈ Typing.forwards i ins, ViewInput p child

/-- Keep the positions needed by the execution graph. Each selected position
    has a bank check and covers all required children of that check. -/
theorem Plan.positions (read : Plan p seed) (wanted : Input → Prop) (root : wanted (key seed)) :
    ∃ used : Shared, key seed ∈ used ∧ ∀ pos ∈ used.toList, ∃ k children, key k = pos ∧ wanted pos ∧
      forwarding p.methods (index p.proceduresByName) k = .ok children ∧
      ∀ v ∈ children.map key, wanted v → v ∈ used := by
  classical
  obtain ⟨seen,first,covered⟩ := read
  let used := Std.HashSet.ofList ((seen.toList.map key).filter (fun x => decide (wanted x)))
  have mem (v) : v ∈ used ↔ (∃ k ∈ seen.toList, key k = v) ∧ wanted v := by
    simp [used,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  refine ⟨used,(mem _).mpr ⟨⟨seed,by simpa using first,rfl⟩,root⟩,?_⟩
  intro pos hit
  obtain ⟨⟨k,m,e⟩,need⟩ := (mem _).mp (Std.HashSet.mem_toList.mp hit)
  obtain ⟨xs,run,inside⟩ := covered _ m
  refine ⟨k,xs,e,need,run,?_⟩
  intro v child value
  obtain ⟨j,m,e⟩ := List.mem_map.mp child
  exact (mem _).mpr ⟨⟨j,inside _ m,e⟩,value⟩

theorem Plan.shares (read : Plan p seed) (type_ : ViewInput p (key seed)) (plain : p.methods = [])
    (all : Reached p on) (children : ForwardsViews p) : ∃ used, key seed ∈ used ∧ Retains p on used := by
  obtain ⟨used,first,positions⟩ := read.positions (ViewInput p) type_
  refine ⟨used,first,fun pos m => ?_⟩
  obtain ⟨⟨inst,i⟩,_,rfl,⟨q,found,s,slot,ty⟩,run,inside⟩ := positions pos m
  have mem := (findDecl?_member found).1
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  obtain ⟨initial_,sites,scope_,safe⟩ := forwarding_safe plain found bound run
  refine ⟨q,found,s,slot,bank_provider initial_ ty,fun loc present on_ => ?_⟩
  rw [←(findDecl?_member found).2] at on_
  obtain ⟨place_,forward_⟩ := safe _ (all _ mem _ scope_ _ present on_)
  refine ⟨bank_keeps ty bound place_,fun child carried => ?_⟩
  have ins : loc.1 ∈ q.code.toList := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp present)
  exact inside _ (forward_ carried) (children _ mem _ _ slot ty _ ins _ carried)

end BankEffects
end Vive.Core

