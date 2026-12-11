-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.ProjectionPlan

/-! All actual operands are accounted for in the prepared frame. Their
    original descriptors are recoverable from the saved parents and
    the returned child descriptors. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Borrowed (Actual Actuals)
namespace Windows

theorem input {j : Nat} {xs : Actuals} (seen : xs[j]? = some x) :
    (Borrowed.callArgs xs n)[j]? = some (some x.encode) := by
  have fit := (List.getElem?_eq_some_iff.mp seen).1
  rw [Borrowed.callArgs,List.getElem?_toArray,List.getElem?_append_left (by simp; omega),List.getElem?_map,seen]
  rfl

theorem output {xs : Actuals} (h : xs.length ≤ j) (b : j < xs.length+n) :
    (Borrowed.callArgs xs n)[j]? = some none := by
  rw [Borrowed.callArgs,List.getElem?_toArray,List.getElem?_append_right (by simp; omega)]
  simp [show j-xs.length < n by omega]

theorem shapes.plain (ok : shapes ws count) (h : count ≤ j) : plain ws j :=
  fun w hit => by have := ok.2 w hit; omega

theorem Chain.prepared (p : Chain s ws 0 ins xs) (ok : shapes ws ins.length) (out : vacant s outs) :
    ∃ kept, prepareCall s (ins++outs) ws = .ok (some (Borrowed.callArgs xs outs.length,kept)) := by
  obtain ⟨as,kept,prep,project⟩ := p.prepare (outs := outs) ok
  have size : as.size = ins.length + outs.length := by simpa using prepare_size prep
  have exact_ : as = Borrowed.callArgs xs outs.length := by
    refine Array.ext (by simp [Borrowed.callArgs,size,p.size]) ?_
    intro j hj hj'
    apply Option.some.inj
    rw [←Array.getElem?_eq_getElem hj,←Array.getElem?_eq_getElem hj']
    by_cases h : j < ins.length
    · obtain ⟨x,item,rel⟩ := p.item j _ (List.getElem?_eq_getElem h)
      rw [Nat.zero_add] at rel
      rw [input item]
      exact rel.prepared (by simp [List.getElem?_append_left h,h]) prep project
    · have k : j-ins.length < outs.length := by omega
      have len := p.size
      have index : (ins ++ outs)[j]? = some outs[j-ins.length] := by
        rw [List.getElem?_append_right (by omega),List.getElem?_eq_getElem k]
      rw [output (by omega) (by omega),prepare_actual prep (ok.plain (by omega)) index]
      have fresh := occupied (out _ (List.getElem_mem k))
      exact congrArg some fresh
  exact ⟨kept,by rwa [←exact_]⟩

theorem preserved {j : Nat} {val : Option Value} {kept : List (Nat × ByteView)}
    (bound : j < (ret : Slots).size) (original : ret[j]? = some val ∨ ∃ v, (j,v) ∈ kept)
    (all : ∀ v, (j,v) ∈ kept → some (Value.byteView v) = val) :
    (restoreParents kept ret)[j]? = some val := by
  induction kept generalizing ret with
  | nil => simpa [restoreParents] using original
  | cons pair tl ih =>
    obtain ⟨i,v⟩ := pair
    let after_ := ret.set! i (some (.byteView v))
    change (restoreParents tl after_)[j]? = _
    apply ih (by simpa [after_] using bound) _ (fun w hit => all w (List.mem_cons_of_mem _ hit))
    by_cases same : i = j
    · subst i
      left
      have := all v (by simp)
      simp [after_,Array.set!_eq_setIfInBounds,bound,this]
    · rcases original with before|⟨w,prior⟩
      · left; simpa [after_,Array.set!_eq_setIfInBounds,same] using before
      · right; exact ⟨w,by simpa [Ne.symm same] using prior⟩

private theorem borrow {x : Actual} {b : Borrow} (a : tie s ws j i x) (h : s[i]? = some (some b.encode)) :
    ∃ child, x = .view child := by
  by_cases unadapted : plain ws j
  · have val := (a.1 unadapted).symm.trans h
    cases x with
    | word _ => cases b <;> cases val
    | view c => exact ⟨c,rfl⟩
  simp [plain] at unadapted
  obtain ⟨w,mem,eq⟩ := unadapted
  obtain ⟨_,_,_,_,seen⟩ := a.2 w mem eq
  exact ⟨_,seen⟩

def Restored (before : Slots) (ins : List Nat) (ret : Slots) :=
  ∀ {j i : Nat} {v : Borrow}, ins[j]? = some i → before[i]? = some (some v.encode) → ret[j]? = some (some v.encode)

theorem Chain.restored (p : Chain s ws 0 ins xs)
    (ready : prepareCall s (ins++outs) ws = .ok (some (Borrowed.callArgs xs n,parents)))
    (out : Borrowed.returned xs ret) : Restored s ins (restoreParents parents ret) := by
  intro j i v idx h
  obtain ⟨x,item,rel⟩ := p.item j i idx
  obtain ⟨d,rfl⟩ := borrow rel h
  have loc : ret[j]? = some (some d.encode) := by simpa using out j d item
  have at_ : (ins++outs)[j]? = some i := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp idx).1,idx]
  obtain ⟨which,all⟩ := prepare_projection ready (List.mem_zipIdx_iff_getElem?.mpr at_)
  rw [occupied h] at which all
  apply preserved (Array.getElem?_eq_some_iff.mp loc).1 _ all
  rcases which with r|r
  · left
    rw [input item] at r
    exact loc.trans r
  · exact .inr r

theorem shapes.emits (ok : shapes ws k)
    (ready : prepareCall s args ws = .ok (some (actual,parents)))
    (out : emitted k n v ret) : emitted k n v (restoreParents parents ret) := by
  refine ⟨out.1,fun i h => ?_⟩
  rw [restoreParents_other parents ret (prepare_plain ready (ok.plain (by omega))).2]
  exact out.2 i h

end Windows

end Vive.Compiler.Correspondence.Lexical
