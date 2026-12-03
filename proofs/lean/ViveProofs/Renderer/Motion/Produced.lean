-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Produced
import ViveProofs.Renderer.Motion.Facts
import ViveProofs.Renderer.Peeling.Transfer

/-! A completed assignment to an unsigned word stores its canonical
    value. It can establish a local operand needed at a later
    declaration, even if the old cell had indeterminate contents. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {w : Worker} {s : Store} {f : Fragment}

private theorem typed (store : Peeling.Declared w s) (slot : (w.vars[i]?).map Variable.ty = some .u64)
    (read : s i = some c) : c.ty = CType.u64 := by
  have eq := congrFun store i
  simp only [Peeling.kinds,Worker.storage,Option.map_map,Function.comp_def,read,Option.map_some] at eq
  exact Option.some.inj (eq.trans slot)

private theorem initialized (store : Peeling.Declared w s) (slot : (w.vars[w.address p]?).map Variable.ty = some .u64)
    (write_ : (State.enter decls s).write w.address (.outer p) val = some after_) : Set w.address after_.store p := by
  unfold State.write at write_
  obtain ⟨c,got,rest⟩ := Option.bind_eq_some.mp write_
  have kind := typed store slot got
  cases writable : c.writable <;> simp [writable,guard] at rest
  · cases rest
  rw [←rest]
  exact ⟨Vive.Core.intWord val,by simp [put,cell,kind,u64_convert,writable]⟩

theorem produced (store : Peeling.Declared w s) (put_ : Produced w (.transfer f) x)
    (ran : f.exec w.address s ops = some out) : Set w.address out.store x := by
  obtain ⟨effect,shape⟩ := put_
  unfold assigned at effect
  split at effect <;> try contradiction
  rename_i decls target rhs next eq
  cases Block.transfer.inj eq
  cases Option.some.inj effect
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,wrote,done⟩ := Option.bind_eq_some.mp rest
  cases done
  exact initialized store shape wrote

end ViveProofs.Renderer.Motion
