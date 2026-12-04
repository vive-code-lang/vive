-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.BankRead
import Vive.Core.Check.Sharing.BankPlan
import Vive.Core.Check.Names
import Vive.Core.Disposal.Specialization

/-! A single bank of byte descriptors can be shared when every
    forwarding path preserves that bank at the active sites. -/
namespace Vive.Core

theorem Typing.Application.formal_byte (app : Application g q ts args ws) (mono : q.params = [])
    (pos : (slot,index) ∈ args.zipIdx) (ty : (g.ty slot).isByteView) :
    ∃ s, q.args[index]? = some s ∧ s.ty.isByteView := by
  obtain ⟨_,len,_,_,_,_,paired,_⟩ := app
  have at_ : args[index]? = some slot := List.mem_zipIdx_iff_getElem?.mp pos
  have valid := (List.getElem?_eq_some_iff.mp at_).1
  let s := q.args[index]'(by omega)
  have here : q.args[index]? = some s := getElem?_pos q.args index (by omega)
  have entry : ((slot,s),index) ∈ (args.zip q.args).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp [List.zip,List.getElem?_zipWith,at_,here]
  have fit : WindowActual.mk slot s.ty (ws.find? (·.position == index)) ∈ actuals q ts args ws := by
    refine List.mem_map.mpr ⟨_,entry,?_⟩
    simp [mono,Disposal.subst_empty]
  rcases (paired _ fit).1 with agree | borrow
  · change g.ty slot = s.ty at agree
    exact ⟨s,here,agree ▸ ty⟩
  rcases Ty.sharedView_cases borrow with ⟨_,eq⟩ | ⟨_,other,_⟩
  · exact ⟨s,here,by rw [show s.ty = .bytes from eq]; rfl⟩
  change g.ty slot = .view true _ at other
  simp [other,Ty.isByteView] at ty

namespace BankEffects
open Typing

def Byte (p : Checked) (k : Input) :=
  Found (p.findProc? k.1) fun q => Found q.decl.args[k.2]? fun s => s.ty.isByteView

instance : Decidable (Byte p k) := by unfold Byte; infer_instance

def Reached (p : Checked) (on : String → Nat → Bool) :=
  ∀ q ∈ p.procs, ∀ sites, q.reachable = .ok sites →
    ∀ loc ∈ q.code.toList.zipIdx, on q.decl.name loc.2 → loc ∈ sites

def ForwardsBytes (p : Checked) :=
  ∀ q ∈ p.procs, ∀ i s, q.decl.args[i]? = some s → s.ty.isByteView →
    ∀ ins ∈ q.code.toList, ∀ child ∈ Typing.forwards i ins, Byte p child

private def positions (p : Checked) (seen : Seen) : Shared :=
  .ofList ((seen.toList.map key).filter (fun k => decide (Byte p k)))

private theorem relevant {pos : Input} : pos ∈ positions p seen ↔ (∃ k ∈ seen, key k = pos) ∧ Byte p pos := by
  simp [positions,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

theorem Plan.shares (read : Plan p seed) (type_ : Byte p (key seed)) (plain : p.methods = [])
    (all : Reached p on) (children : ForwardsBytes p) : ∃ used, key seed ∈ used ∧ Retains p on used := by
  obtain ⟨seen,covered,plan⟩ := read
  refine ⟨positions p seen,relevant.mpr ⟨⟨seed,covered,rfl⟩,type_⟩,?_⟩
  intro pos m
  obtain ⟨⟨⟨inst,i⟩,k,rfl⟩,q,found,s,slot,ty⟩ := relevant.mp (show pos ∈ positions p seen by simpa using m)
  have mem := (findDecl?_member found).1
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  obtain ⟨kids,run,inside⟩ := plan _ k
  obtain ⟨initial_,sites,scope_,safe⟩ := forwarding_safe plain found bound run
  refine ⟨q,found,s,slot,bank_provider initial_ ty,fun loc present on_ => ?_⟩
  rw [←(findDecl?_member found).2] at on_
  obtain ⟨place_,forward_⟩ := safe _ (all _ mem _ scope_ _ present on_)
  refine ⟨bank_keeps ty bound place_,fun child carried => ?_⟩
  have ins : loc.1 ∈ q.code.toList := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp present)
  obtain ⟨target,edge,mapped⟩ := List.mem_map.mp (forward_ carried)
  exact relevant.mpr ⟨⟨target,inside _ edge,mapped⟩,children _ mem _ _ slot ty _ ins _ carried⟩

end BankEffects
end Vive.Core

