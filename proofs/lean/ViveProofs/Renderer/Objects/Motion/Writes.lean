-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Values

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Vars Slots)
open Vive.C.Scalar (Place Expr)
open Vive.C.Scalar.Motion (sources Memo Need)
open Renderer.Motion (cell)
open Words (number)

open Vive.C.Objects.Machine (lookup index put converted scalar contents Datum)
variable {vs : Vars} {s t : Slots} {p : Place} {e : Expr}

private theorem available (wide : localWord vs p = true) (ev : (Expr.load (.outer p)).eval (lookup vs s) = some x) :
    Known vs s p := by
  refine ⟨wide,?_⟩
  have same : lookup vs s (.outer p) = scalar vs s p := by cases p <;> first | rfl | cases wide
  have ty : Vive.C.Objects.Machine.numeric vs p = some .u64 := by cases p <;> simp [localWord] at wide <;> assumption
  rw [Expr.eval,same] at ev
  cases value : Vive.C.Objects.Machine.get vs s p with
  | none => simp [scalar,ty,value,Option.bind_eq_some] at ev
  | some d =>
    cases d with
    | number v => exact ⟨v,rfl⟩
    | _ => simp [scalar,ty,value,contents,Option.bind_eq_some] at ev

private theorem write (done : put vs s p v = some t) :
    ∃ i w, index vs p = some i ∧ i < s.size ∧ t = s.set! i (some (.number w)) := by
  simp [put,Vive.C.Objects.Machine.set,converted,Option.bind_eq_some,guard] at done
  obtain ⟨_,_,i,at_,bound,rfl⟩ := done
  exact ⟨i,_,at_,bound,rfl⟩

private theorem separate (written : index vs dst = some i) (other : index vs dst ≠ index vs p) :
    Kept vs s (s.set! i val) p := by
  cases hit : index vs p with
  | none => simp [Kept,Vive.C.Objects.Machine.get,hit]
  | some j =>
    have ne : i ≠ j := fun e => other (by rw [written,hit,e])
    simp [Kept,Vive.C.Objects.Machine.get,hit,Array.getElem?_setIfInBounds_ne ne]

theorem assign (ok : Assigns vs dst e old next) (ready : Ready vs s cache old)
    (read_ : e.eval (lookup vs s) = some x) (wrote : put vs s dst x.val = some t) :
    Ready vs t cache next := by
  obtain ⟨i,w,at_,bound,rfl⟩ := write wrote
  apply updated ready ok (fun p ne => separate at_ ne)
  intro p known
  simp [defines] at known
  rcases known with ⟨wide,rfl|⟨rfl,ne⟩⟩
  · exact ⟨wide,w,by simp [Vive.C.Objects.Machine.get,at_,bound]⟩
  · unfold Known
    rw [separate (s := s) at_ ne]
    exact available wide read_

end ViveProofs.Renderer.Objects.Motion
