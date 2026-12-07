-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Objects
import ViveProofs.Renderer.Floating.Flow.Frame
import ViveProofs.Renderer.Workers.Tables

/-!
The selected Core frame and the corresponding IEEE worker share one table subscript. The bounds test controls both the read and the write.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Arithmetic (AtPhysicalFrame AtFrame)
open Typed
open Native.FloatingC.Flow (Places homes tabulation)
open Vive.C.Floating (Worker Fragment Platform)
open Vive.C.Scalar (Variable Address Store)
open Native.ScalarC.Workers (outside table)
variable {stored : Bool}
variable {q : CheckedProc} {i pc : Nat} {t : WordTable} {slots : Slots}
  {vs : Places} {addr : Address} {store : Store} {var : Variable}

theorem tabulated (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.lookup i t) yes no)) :
    ∃ k, readArg slots (.reg i) = .ok k ∧
      match t.words[k.toNat]? with
      | none => AtPhysicalFrame p root notes ⟨q,no,slots⟩
      | some value => AtPhysicalFrame p root notes ⟨q,yes,slots.set! i (some (.word value))⟩ := by
  obtain ⟨pt,st,types,reads,flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have refs := sources reads
  operand_facts at refs
  have shape := types.1
  simp only [Typing.Shape] at shape
  have live := st.retire (.lookup i t)
  have data_ := live.facts (args := #[])
  obtain ⟨k,read_⟩ := data_.word (x := .reg i) (by
    open FrameOccupancy.Composition in
    simp [WordOperand,refs,shape,layout,data_fits])
  refine ⟨k,read_,?_⟩
  cases found : t.words[k.toNat]? with
  | none =>
    apply flow (.refusal (by
      obtain ⟨_,vac⟩ := pt
      cases vac <;> rfl))
    exact live
  | some value =>
    have ran : runOp {} slots {} (.lookup i t) = .ok ⟨true,slots.set! i (some (.word value)),{}⟩ := by
      simp [runOp,read_,found,bind,Except.bind,pure,Except.pure]
    exact flow .success (live.simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?]))

theorem tabulation_exec (host : Platform) (state : Space vs addr store slots) (place : vs i = some var)
    (word : var.ty = .u64) (size : t.words.size < 2^64) (read_ : readArg slots (.reg i) = .ok k) :
    (tabulation var t yes no stored).exec host addr store =
      some (exit addr store var.place (Vive.C.label yes) (Vive.C.label no) (t.words[k.toNat]?.map Reference.Value.word)) := by
  let block := tabulation var t yes no stored
  obtain ⟨cell,hit,kind,write⟩ := state.allocated place
  apply Performs.exec (block := block) _ hit (kind.trans word) write
  have pos : (homes vs).arg (.reg i) = some (.load (.outer var.place)) := by
    simp [ScalarC.Homes.arg,homes,place,word]
  have key := arg state pos read_
  have test := Workers.outside_test key size
  have next : Vive.C.Floating.redirect (lookup addr store) block.branch =
      some (if k.toNat < t.words.size then none else some (Vive.C.label no)) := by
    unfold Test at test
    simp only [block,tabulation,Vive.C.Floating.redirect,test]
    by_cases good : k.toNat < t.words.size <;> simp [good,Vive.C.Scalar.truth]
  cases found : t.words[k.toNat]? with
  | none =>
    have outside_ : ¬k.toNat < t.words.size := by simpa using found
    exact .refuse (by simpa [outside_] using next)
  | some value =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨_,cell⟩ := Workers.entry_value stored key found
    exact .assign (by simpa [inside] using next) cell rfl

end ViveProofs.Renderer.Floating.Flow
