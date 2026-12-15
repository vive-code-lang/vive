-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Public
import Vive.Core.Reference.FrameOccupancy.Layout
import ViveProofs.CoreSyntax.Delimiter

/-! The wrapper's logical operand positions agree with the live
    prefix and its staged words with the entire output suffix. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.Core Native.ViewC
open Vive.C.Views (Mode)
open Vive.C.Views.Public (Wrapper)

theorem wideLayout (wide : wideInteger ty) : Reference.FrameOccupancy.Composition.layout rs ty = .word := by
  cases hit : ty.intDomain? with
  | none => simp [wideInteger,hit] at wide
  | some d =>
    have different : d ≠ .octet := by
      rintro rfl
      simp [wideInteger,hit] at wide
      contradiction
    simp [Reference.FrameOccupancy.Composition.layout_integer hit,
      Reference.FrameOccupancy.Composition.Layout.integer,different]

structure SignatureOf (d : Proc) (w : Wrapper) (fits : Ty → Bool) : Prop where
  active : d.args.filter (·.live) = d.args.take w.inputs.length
  inactive : (d.args.filter (!·.live)).length = w.outputs.length
  arity : d.args.length = w.inputs.length + w.outputs.length
  input : ∀ (i : Nat) mode, w.inputs[i]? = some mode →
    ∃ a, d.args[i]? = some a ∧ a.live ∧ kind? a.ty = some mode.kind
  output : ∀ j < w.outputs.length,
    ∃ a, d.args[w.inputs.length+j]? = some a ∧ a.live = false ∧ fits a.ty ∧ d.liveOnExit true a

abbrev Signature (d : Proc) (w : Wrapper) := SignatureOf d w wordCarrier

private theorem mapped {f : α → Option β} {xs : List α} (map : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) x, xs[i]? = some x → f x = ys[i]? := by
  induction xs generalizing ys with
  | nil => cases map; simp
  | cons x xs ih =>
    simp only [List.mapM_cons] at map
    cases h : f x <;> simp [h] at map
    cases t : xs.mapM f <;> simp [t] at map
    subst ys
    obtain ⟨eq,read⟩ := ih t
    refine ⟨by simp [eq],?_⟩
    intro i a hit
    cases i with
    | zero => cases hit; exact h
    | succ j => exact read j _ hit

private theorem unguard {b : Bool} {x : Option α} (eq : (do guard b; x) = some y) : b = true ∧ x = some y := by
  cases b
  · cases eq
  · exact ⟨rfl,eq⟩

theorem signatureOf {w : Wrapper} (form : layoutOf q fits = some (w.inputs.map Mode.kind,w.outputs.length)) :
    SignatureOf q w fits := by
  unfold layoutOf at form
  generalize split_ : List.span (·.live) q.args = pair at form
  obtain ⟨params,res⟩ := pair
  have cut := CoreSyntax.cut_iff.mp split_
  dsimp only at form
  obtain ⟨_,form⟩ := unguard form
  obtain ⟨types,found,rest⟩ := Option.bind_eq_some.mp form
  obtain ⟨outs,eq⟩ := unguard rest
  obtain ⟨ks,n⟩ := Prod.mk.inj (Option.some.inj eq)
  have param := mapped (found.trans (congrArg some ks))
  have len : params.length = w.inputs.length := by simpa using param.1
  have off : ∀ a ∈ res, a.live = false := by
    intro a h
    have := List.all_eq_true.mp outs a h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at this
    exact this.1.1
  have active : params.filter (·.live) = params := List.filter_eq_self.mpr cut.items
  have unused : res.filter (·.live) = [] := List.filter_eq_nil_iff.mpr (by simpa using off)
  have inactive : res.filter (!·.live) = res := List.filter_eq_self.mpr (by simpa using off)
  have before : params.filter (!·.live) = [] := List.filter_eq_nil_iff.mpr (by simpa using cut.items)
  refine ⟨by simp [cut.source,active,unused,←len],by simp [cut.source,inactive,before,n],by simp [cut.source,len,n],?_,?_⟩
  · intro i mode hit
    have inside : i < params.length := len.symm ▸ (List.getElem?_eq_some_iff.mp hit).1
    let a := params[i]
    refine ⟨a,by simp [cut.source,List.getElem?_append_left inside,a,inside],cut.items _ (List.getElem_mem _),?_⟩
    have h := param.2 i a (List.getElem?_eq_getElem inside)
    simpa [hit] using h
  · intro j bound
    have inside : j < res.length := by omega
    let a := res[j]
    have pos : q.args[w.inputs.length+j]? = some a := by
      rw [cut.source,List.getElem?_append_right (by omega),len]
      rw [show w.inputs.length + j - w.inputs.length = j by omega]
      exact List.getElem?_eq_getElem inside
    have ok := List.all_eq_true.mp outs a (List.getElem_mem _)
    refine ⟨a,pos,?_⟩
    simpa [and_assoc] using ok

theorem signature {w : Wrapper} (form : shape q = some (w.inputs.map Mode.kind,w.outputs.length)) :
    Signature q.decl w := signatureOf form

end ViveProofs.Renderer.Views.ABI
