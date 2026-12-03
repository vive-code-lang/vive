-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Allocation

/-! Repeated value arguments are evaluated from the same calling
    state and assigned to distinct objects. On another invocation
    the same stack position is initialized from the new declaration. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar Vive.C.Scalar.Shared
variable {f : Frame} {site : Invocation} {addr : Address} {params : List Variable}
variable {n i j source : Nat} {heap locals : Store} {ty : CType} {cell : Cell} {x : Int}

def ByValue (site : Invocation) (addr : Address) (params : List Variable) (i source : Nat) (ty : CType) :=
  ∃ arg formal, site.args[i]? = some arg ∧ params[i]? = some formal ∧ addr arg.place = source ∧
    arg.pointer = false ∧ formal.pointer = false ∧ formal.ty = ty

theorem copied (arg : ByValue site addr params i source ty)
    (old : f.view heap source = some cell) (live : cell.contents = some x) :
    let dst := (f.nest site addr n).slot i
    dst = f.limit + i ∧ f.allocate site addr params locals heap dst = some ⟨ty,some (ty.convert x),true⟩ := by
  obtain ⟨a,v,actual,formal,slot,mode,kind,rfl⟩ := arg
  have free : borrowed site addr i = none := by simp [borrowed,actual,mode]
  have pos := (List.getElem?_eq_some_iff.mp formal).1
  have high : ¬ f.limit + i < f.limit := by omega
  have offset : f.limit + i - f.limit = i := by omega
  simp only [fresh_slot free,Frame.allocate,if_neg high,offset,if_pos pos,physical,free,converted]
  simp [Invocation.transferred,actual,formal,Actual.pass,slot,mode,kind,guard,old,live]

theorem repeated (args : ByValue site addr params i source ty) (more : ByValue site addr params j source ty)
    (diff : i ≠ j) (old : f.view heap source = some cell) (live : cell.contents = some x) :
    let child := f.nest site addr n
    let mem := f.allocate site addr params locals heap
    child.slot i ≠ child.slot j ∧ child.view mem i = child.view mem j ∧
      ∀ c, child.view (put mem (child.slot i) c) j = child.view mem j := by
  obtain ⟨first,x⟩ := copied (locals := locals) (n := n) args old live
  obtain ⟨next,y⟩ := copied (locals := locals) (n := n) more old live
  have apart : (f.nest site addr n).slot i ≠ (f.nest site addr n).slot j := by rw [first,next]; omega
  exact ⟨apart,x.trans y.symm,fun _ => if_neg apart⟩

theorem fresh_local {w : Worker B} (arity : site.args.length = w.params.length)
    (local_ : w.params.length ≤ i) (decl : w.vars[i]? = some var) :
    (f.nest site addr w.vars.length).slot i = f.limit + i ∧
      f.allocate site addr w.params (w.storage []) heap (f.limit + i) = some ⟨var.ty,none,true⟩ := by
  have missing : site.args[i]? = none := List.getElem?_eq_none (by omega)
  have localSlot : borrowed site addr i = none := by simp [borrowed,missing]
  have high : ¬ f.limit + i < f.limit := by omega
  have offset : f.limit + i - f.limit = i := by omega
  refine ⟨fresh_slot localSlot,?_⟩
  simp [Frame.allocate,high,offset,Nat.not_lt.mpr local_,Worker.storage,decl]

end ViveProofs.Renderer.Shared
