-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace WordEquality

open FrameOccupancy.Composition

def code : List Instr := [.step (.equalViews 2 0 1) 1 1,.ret true]

def args (a b : View) (out : Option Value) := #[a.slot,b.slot,out]

def region (a : View) := a.data.extract a.first (a.first+a.n)

private def unpack : Value → UInt64
  | .word x => x
  | _ => 0

private theorem inject {xs ys : Array UInt64} (same : xs.map Value.word = ys.map Value.word) : xs = ys := by
  have eq := congrArg (Array.map unpack) same
  simpa [Array.map_map,Function.comp_def,unpack] using eq

def Words (v : View) := ∀ x ∈ v.data, ∃ w, x = Value.word w

private theorem extract (source : liveAt slots i = .ok v.value) (valid : Words v) :
    ∃ xs, wordSliceValues slots i = .ok xs ∧ xs.map Value.word = region v := by
  have view_ : readSlice slots i = .ok v.elements := by
    simp [readSlice,source,View.elements,View.value,View.range,bind,pure,Except.bind,Except.pure]
  have arr : v.elements.array = v.data := by simp [View.elements,Array.toSubarray,v.inside]
  have each : ∀ x ∈ v.elements.array, Shaped [] .word x := by
    rw [arr]
    intro x hx
    obtain ⟨w,rfl⟩ := valid x hx
    exact .word
  obtain ⟨xs,values,part⟩ := wordSliceValues_exact view_ each
  exact ⟨xs,values,by simpa [region,IndexedBuffer.materialize,View.elements,Array.toSubarray,v.inside] using part⟩

theorem run (body : Body q code 0) (a : Words v) (b : Words pat) :
    Decides p pol q m (args v pat) (region v = region pat) := by
  let s := (Bank.empty.set 0 v.slot).set 1 pat.slot
  have left : liveAt (packed 3 s) 0 = .ok v.value := rfl
  have right : liveAt (packed 3 s) 1 = .ok pat.value := rfl
  obtain ⟨xs,x,hx⟩ := extract left a
  obtain ⟨ys,y,hy⟩ := extract right b
  let t := xs == ys
  have compare : equalViewValues (packed 3 s) m 0 1 = .ok t := by
    simp [equalViewValues,left,x,y,View.value,View.range,bind,pure,Except.bind,Except.pure,t]
  have semantic : t = true ↔ region v = region pat := by
    rw [←hx,←hy]
    exact ⟨fun h => congrArg _ (eq_of_beq h),fun h => by rw [show t = (xs == ys) from rfl,inject h]; simp⟩
  apply decideResult
  refine Produces.start body (s := s) (n := 3) ?_ rfl
  refine At.write (body.site 0) 2 (StructuralKeys.bit t) ?_ ?_
  · simp [runOp,compare,StructuralKeys.bit,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  exact At.finish (body.site 1) (args v pat (word (StructuralKeys.bit t))) rfl ⟨t,rfl,rfl,rfl,semantic⟩

end WordEquality

end ViveProofs.Libraries.Slices
