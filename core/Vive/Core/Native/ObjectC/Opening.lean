-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Correspondence

namespace Vive.Core.Native.ObjectC
open Reference
open C.Objects (View Inputs)
open ScalarC (Homes)
variable {h : Homes} {env : Inputs Value} {slots : Slots} {m : Memory}

private theorem repeated (xs : List Nat) (x : α) : xs.mapM (fun _ => some x) = some (List.replicate xs.length x) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [List.mapM_cons,ih,List.replicate_succ]

theorem fill (place : h.place dst = some target) (input : liveAt slots src = .ok x) (contents : env.element source = some x) :
    Paired policy h yes no slots m (.fill dst src count) (C.Objects.fill env m.regions target source count yes) := by
  let values := List.replicate count x
  refine ⟨⟨true,slots.set! dst (some (.record values)),m⟩,C.Objects.assign m.regions yes target (.array values),?_,?_,.publish place .filled⟩
  · simp [runOp,objectOp,input,values,bind,Except.bind,pure,Except.pure]
  · simp [C.Objects.fill,contents,repeated,values]

private def published (slots : Slots) (m : Memory) (dst : Nat) : Option ByteView → Effect
  | some child => ⟨true,slots.set! dst (some (.byteView child)),m⟩
  | none => ⟨false,slots,m⟩

private theorem ref_window (size : 0 < l.size) (src : readByteView slots a = .ok parent)
    (start : readArg slots off = .ok o) (len : readArg slots n = .ok count) :
    runOp policy slots m (.object (.view dst a off n l)) =
      .ok (published slots m dst (opened 0 parent o.toNat count.toNat l)) := by
  simp only [runOp,objectOp,src,start,len,bind,Except.bind,pure,Except.pure,opened,ByteView.window]
  by_cases bound : o.toNat + count.toNat*l.size > parent.length
  · simp [bound,published]
  by_cases empty : count.toNat = 0
  · have fit : ¬o.toNat > parent.length := by simpa [empty] using bound
    simp [fit,empty,published]
  have nz := Nat.mul_ne_zero empty (show l.size ≠ 0 by omega)
  by_cases aligned : (parent.start+o.toNat) % l.alignment = 0 <;> simp [bound,empty,nz,aligned,published]

theorem window {v : View} (place : h.place dst = some target)
    (src : readByteView slots a = .ok (logical v)) (start : readArg slots off = .ok o)
    (len : readArg slots n = .ok count) (geo : Geometric l)
    (span : b.toNat+v.start.toNat+v.length.toNat ≤ 2^64) (base : b.toNat % l.alignment = 0) :
    Paired policy h yes no slots m (.view dst a off n l)
      (C.Objects.window m.regions target v b o count l.size l.alignment yes no) := by
  have ref := ref_window (policy := policy) (m := m) (dst := dst) geo.1 src start len
  rw [← equivalent geo span base] at ref
  cases opened : v.window b o count l.size l.alignment <;> rw [opened] at ref
  · refine ⟨_,_,ref,?_,.refused⟩
    simp [C.Objects.window,guard,geo.1,geo.2.1,geo.2.2.1,geo.2.2.2,opened]
  · refine ⟨_,_,ref,?_,.publish place .window⟩
    simp [C.Objects.window,guard,geo.1,geo.2.1,geo.2.2.1,geo.2.2.2,opened]

end Vive.Core.Native.ObjectC
