-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Regions

/-! Convert public range checks into separation of the same source
    arguments. This supplies the root demands for nested copies. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference
open C.Views (Location Descriptor Mode Admitted)
open C.Views.Public (Wrapper)
open Native.Transfers.Separation (Separate Supplied)
variable {w : Wrapper} {h : Caller} {m : Memory} {i j : Nat} {slot : Core.Slot} {x : ByteView}

private theorem logical_at (read : (h.logical n)[i]! = some (.byteView x)) :
    ∃ d, h.inputs[i]? = some (.view d) ∧ x = viewOf d := by
  rw [CallInventory.value_eq_join] at read
  by_cases low : i < h.inputs.length
  · cases actual : h.inputs[i]? with
    | none => simp [low] at actual
    | some value =>
      rw [(input actual).1] at read
      cases value <;> cases read
      exact ⟨_,rfl,rfl⟩
  · simp [Caller.logical,List.getElem?_append,low,List.getElem?_replicate] at read
    split at read <;> cases read

private theorem writable_kind {ty : Ty} (yes : ty.byteCarrier = .mutbytes) :
    Native.ViewC.kind? ty = some (.bytes true) := by
  cases ty <;> first | rfl | contradiction | skip
  case packedBytes w f => cases w <;> first | rfl | contradiction

private theorem region (args : Operands w h m) (sig : SignatureOf decl w fits) (supplied : decl.args[i]? = some slot)
    (read : (h.logical n)[i]! = some (.byteView x)) :
    ∃ edit, C.Views.Region.view i edit ∈ w.regions ∧ (slot.ty.byteCarrier = .mutbytes → edit) ∧ Encodes (h.view i) x := by
  obtain ⟨d,has,rfl⟩ := logical_at read
  have small := (List.getElem?_eq_some_iff.mp has).1
  rw [args.size] at small
  have pos := List.getElem?_eq_getElem small
  obtain ⟨a,get,_,kind⟩ := sig.input _ _ pos
  cases Option.some.inj (supplied.symm.trans get)
  have accept := args.supplied _ _ _ pos has
  cases mode : w.inputs[i].kind with
  | word | loan | flag | fixed | aggregate => simp [mode,Accepts] at accept
  | bytes edit =>
    refine ⟨edit,member (by simp [pos,mode]),?_,?_⟩
    · intro ty
      simpa [writable_kind ty,mode] using kind
    · simp only [Caller.view,has]
      have ok : Valid m d := by simpa [mode,Accepts] using accept
      cases ok.holds with | view enc _ => exact enc

theorem Operands.separation {q : CheckedProc} (args : Operands w h m) (ad : Admitted h.addresses w.regions)
    (sig : SignatureOf q.decl w fits) : Native.Transfers.Separation.Supplied q.decl (entrySlots q (h.logical w.outputs.length)) := by
  intro i j needed
  have width : (h.logical w.outputs.length).size = q.decl.args.length := by simp [Caller.logical,sig.arity,args.size]
  rcases Bool.or_eq_true_iff.mp needed with needed | empty
  case inr => exact Separate.empty (width ▸ empty)
  cases left : q.decl.args[i]? <;> cases right : q.decl.args[j]? <;> simp [ByteRanges.separateArgs,left,right] at needed
  obtain ⟨⟨distinct,_⟩,edit⟩ := needed
  apply Separate.entry _ (width.symm ▸ (List.getElem?_eq_some_iff.mp left).1) (width.symm ▸ (List.getElem?_eq_some_iff.mp right).1)
  intro x y src dst r k a b
  obtain ⟨er,s,_,e⟩ := region args sig left src
  obtain ⟨ew,t,perm,f⟩ := region args sig right dst
  cases perm edit
  obtain ⟨p,_,rfl,_⟩ := encoded e a
  obtain ⟨u,hu,addr⟩ := respective (p:=⟨p.region,k⟩) (encoded e a)
  obtain ⟨v,hv,ptr⟩ := respective (p:=⟨p.region,k⟩) (encoded f b)
  have same := (exclusive ad t s rfl hv hu ptr addr).1
  exact distinct (C.Views.Region.view.inj same.symm).1

theorem Operands.ranges {im : Native.ViewC.Group.Image p root sym unit cfg rule}
    (args : Operands w h m) (ad : Admitted h.addresses w.regions) (sig : SignatureOf im.proc.decl w fits) :
    im.ranges (h.logical w.outputs.length) :=
  im.separation.origin im.found (args.separation ad sig)

theorem Operands.body (ok : Operands w h m) (ad : Admitted h.addresses w.regions)
    (a : Body source root sym unit) (orig : SignatureOf a.original.decl w before)
    (target : SignatureOf a.image.proc.decl w after_) (passed : a.image.definition.worker.params.map C.Views.Variable.mode = w.modes) :
    a.Entry m (h.logical w.outputs.length) (h.actuals w.outputs.length) := by
  have count := congrArg List.length passed
  simp only [Wrapper.modes,List.length_append,List.length_map] at count
  exact ⟨ok.inputs orig,ok.ranges ad target,ok.inputs target,count.symm ▸ ok.storage⟩

theorem Operands.entry {a : Artifact req source root origin profile} (ok : Operands a.header.wrapper h m)
    (ad : Admitted h.addresses a.header.wrapper.regions) :
    a.Entry m (h.logical a.header.wrapper.outputs.length) (h.actuals a.header.wrapper.outputs.length) :=
  ok.body ad a.toBody (signature a.header.layout) (signature a.layout) a.arguments

end ViveProofs.Renderer.Views.ABI
