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
    (write_ : (State.enter decls s).write w.address (.outer p) val = some after_) :
    after_.store (w.address p) = some (cell (Vive.Core.intWord val)) := by
  unfold State.write at write_
  obtain ⟨c,got,rest⟩ := Option.bind_eq_some.mp write_
  have kind := typed store slot got
  cases writable : c.writable <;> simp [writable,guard] at rest
  · cases rest
  rw [←rest]
  simp [put,cell,kind,u64_convert]

theorem assigned_value (store : Peeling.Declared w s) (slot : (w.vars[w.address p]?).map Variable.ty = some .u64)
    (ran : (Fragment.mk decls [.assign (.outer p) e] next).exec w.address s ops = some out) :
    ∃ val, e.eval ((State.enter decls s).lookup w.address) ops = some val ∧
      out.store (w.address p) = some (cell (Vive.Core.intWord val.val)) := by
  obtain ⟨val,eval_,after_⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,wrote,done⟩ := Option.bind_eq_some.mp after_
  cases done
  exact ⟨val,eval_,initialized store slot wrote⟩

theorem produced (store : Peeling.Declared w s) (put_ : Produced w (.transfer f) x)
    (ran : f.exec w.address s ops = some out) : Set w.address out.store x := by
  obtain ⟨effect,shape⟩ := put_
  unfold assigned at effect
  split at effect <;> try contradiction
  rename_i decls target rhs next eq
  cases Block.transfer.inj eq
  cases Option.some.inj effect
  obtain ⟨_,_,found⟩ := assigned_value store shape ran
  exact ⟨_,found⟩

end ViveProofs.Renderer.Motion
