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

private theorem ref_window {l : ObjectShape.Layout} (size : 0 < l.size) (src : readByteView slots a = .ok parent)
    (start : readArg slots off = .ok o) (len : readArg slots n = .ok count) :
    runOp policy slots m (.object (.view dst a off n ⟨l,.fromBytes⟩)) =
      .ok (published slots m dst (opened 0 parent o.toNat count.toNat l)) := by
  simp +decide only [runOp,objectOp,src,start,len,bind,Except.bind,pure,Except.pure,opened,ByteView.window,ObjectShape.Opening.byElement,Bool.false_eq_true,↓reduceIte]
  by_cases bound : o.toNat + count.toNat*l.size > parent.length
  · simp [bound,published]
  by_cases empty : count.toNat = 0
  · have fit : ¬o.toNat > parent.length := by simpa [empty] using bound
    simp [fit,empty,published]
  have nz := Nat.mul_ne_zero empty (show l.size ≠ 0 by omega)
  by_cases aligned : (parent.start+o.toNat) % l.alignment = 0 <;> simp [bound,empty,nz,aligned,published]

theorem window {v : View} {l : ObjectShape.Opening} (place : h.place dst = some target)
    (src : readByteView slots a = .ok (logical v)) (start : readArg slots off = .ok o)
    (len : readArg slots n = .ok count) (geo : Geometric l.layout)
    (span : b.toNat+v.start.toNat+v.length.toNat*l.parentStride ≤ 2^64)
    (base : l.byElement = false → b.toNat % l.layout.alignment = 0) :
    Paired policy h yes no slots m (.view dst a off n l)
      (C.Objects.window m.regions target v b o count l.layout.size l.layout.alignment l.mode yes no) := by
  have ref : runOp policy slots m (.object (.view dst a off n l)) =
      .ok (published slots m dst ((v.opening b o count l.layout.size l.layout.alignment l.mode).map logical)) := by
    rcases l with ⟨layout,_ | _ | _⟩
    · simp +decide only [ObjectShape.Opening.parentStride, ObjectShape.Opening.byElement, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at span
      rw [ref_window geo.1 src start len, ← equivalent geo span (base rfl)]
      rfl
    · rw [elements geo.1 span]
      simp +decide only [runOp,objectOp,src,start,len,bind,Except.bind,pure,Except.pure,
        ObjectShape.Opening.byElement,reduceCtorEq,false_and,or_false,↓reduceIte,narrowed]
      split <;> rfl
    · rw [octets geo.1 geo.2.1 span]
      simp +decide only [runOp,objectOp,src,start,len,bind,Except.bind,pure,Except.pure,
        ObjectShape.Opening.byElement,true_and,↓reduceIte,narrowed]
      by_cases large : count.toNat*layout.size ≥ 2^64
      · simp [large,published]
      simp only [large,if_false,or_false]
      split <;> rfl
  cases opened : v.opening b o count l.layout.size l.layout.alignment l.mode <;> rw [opened] at ref
  · refine ⟨_,_,ref,?_,.refused⟩
    simp [C.Objects.window,guard,geo.1,geo.2.1,geo.2.2.1,geo.2.2.2,opened]
  · refine ⟨_,_,ref,?_,.publish place .window⟩
    simp [C.Objects.window,guard,geo.1,geo.2.1,geo.2.2.1,geo.2.2.2,opened]

end Vive.Core.Native.ObjectC
