-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.CallResults
import ViveProofs.CoreSyntax.Call.Actuals
import ViveProofs.CoreSyntax.Call.Limit

/-! Named permit roots index actual input bindings. A scalar
    writeback contributes its source position. Without an explicit
    argument list, positions follow the caller's formal slots. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Source.Call (resultArguments parseInputs parse)
open Vive.Core (Proc)
open Vive.Core.Syntax (callLimit)
open Vive.Core.Effects (Permit parseLimit)
open Permissions (Limits)

def before (args : List String) := args.takeWhile (fun w => !["->","else","?"].contains w)
def formals (p : Proc) := p.args.map (·.name)
def inputs (p : Proc) (groups : List Input) := (chosen groups).getD ((formals p).map bare)

private theorem originals (p : Proc) (gs : List Input) :
    ((chosen gs).map (List.map Prod.fst)).getD (formals p) = (inputs p gs).map Prod.fst := by
  unfold inputs
  cases chosen gs <;> simp [List.map_map,Function.comp_def,bare]

theorem applied (p : Proc) (gs : List Input) :
    ((parse (gs.map (actual target p.body.size))).operands).getD (formals p) = (inputs p gs).map (actual target p.body.size) := by
  rw [positions]
  unfold inputs
  cases chosen gs <;> simp [List.map_map,Function.comp_def,bare,actual]

theorem inputs_policy_iff : Vive.Core.Syntax.limitFor p op args = .ok ps ↔
    ∃ gs, Groups args gs ∧ Limits ((inputs p gs).map Prod.fst) op ps := by
  have raw : Vive.Core.Syntax.limitFor p op args = (parseInputs args >>= fun call_ => parseLimit op (call_.operands.getD (formals p))) := rfl
  rw [raw,Header.bind_iff]
  constructor
  · rintro ⟨_,ok,read⟩
    obtain ⟨gs,group,rfl⟩ := binding_iff.mp ok
    rw [bundle,originals] at read
    exact ⟨gs,group,Permissions.limit_iff.mp read⟩
  · rintro ⟨gs,group,limits⟩
    exact ⟨_,binding_iff.mpr ⟨gs,group,rfl⟩,by rw [bundle,originals]; exact Permissions.limit_iff.mpr limits⟩

theorem policy_iff : callLimit p op args = .ok ps ↔
    ∃ gs, Groups (before args) gs ∧ Limits ((inputs p gs).map Prod.fst) op ps := inputs_policy_iff

theorem plain_policy (no : "=>" ∉ before args) :
    callLimit p op args = parseLimit op ((parse (before args)).operands.getD (formals p)) := by
  change (parseInputs (before args) >>= fun call_ => parseLimit op (call_.operands.getD (formals p))) = _
  simp only [plain_inputs no,bind,Except.bind]

def First (slots : List Input) (k : String) (i : Nat) :=
  ∃ h : i < slots.length, slots[i].1 = k ∧ ∀ j (lt : j < i), slots[j].1 ≠ k

theorem first_iff : Index (slots.map Prod.fst) k i ↔ First slots k i := by
  simp only [Index,First,List.length_map,List.getElem_map]

def Selected (slots : List Input) (op : String) (p : Permit) :=
  ∃ body words word key, Permissions.enclosed op body ∧ Text.Delimited ',' body.toList words ∧
    word ∈ words ∧ Permissions.Spells word p.effect key p.fields ∧
      (Text.Natural key p.slot ∨ ((¬∃ i, Text.Natural key i) ∧ First slots key p.slot))

theorem selected (ls : Limits (slots.map Prod.fst) op ps) : ∀ p ∈ ps, Selected slots op p := by
  obtain ⟨body,bounds,c⟩ := ls
  cases c with
  | empty => simp
  | items _ parts all =>
    intro p m
    obtain ⟨w,mem,key,syntax_,root⟩ := all.right m
    exact ⟨body,_,w,key,bounds,parts,mem,syntax_,by simpa only [Permissions.Root,first_iff] using root⟩

theorem policy (ok : callLimit p op args = .ok ps) :
    ∃ gs, Groups (before args) gs ∧ ∀ permit ∈ ps, Selected (inputs p gs) op permit := by
  obtain ⟨gs,h,ls⟩ := policy_iff.mp ok
  exact ⟨gs,h,selected ls⟩

end ViveProofs.CoreSyntax.Call.Forwarding
