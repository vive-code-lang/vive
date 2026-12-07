-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Transfers
import ViveProofs.Renderer.Words.Division

/-!
# Operand snapshots for unsigned division in mixed workers

Both operands are read before either destination is updated. A
zero divisor takes the refusal edge with the original store. A
nonzero divisor produces the mathematical quotient and remainder,
while every adjacent IEEE slot retains its encoding.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Arithmetic (AtPhysicalFrame AtFrame)
open Typed
open Native.FloatingC.Flow (Places homes Full)
open Vive.C.Floating (Worker)
open Vive.C.Scalar (Variable Address Store)
open Words.Division (values Room save dest Outer)

variable {q : CheckedProc} {i j pc : Nat} {slots : Slots} {vs : Places} {addr : Address} {store : Store}

theorem zero_divisor (read : readArg slots y = .ok 0) : (Op.divmod i j x y).canTakeFailure := by
  cases y with
  | reg => rfl
  | lit n => cases read; rfl

theorem division (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.divmod i j x y) yes no)) :
    ∃ a b, readArg slots x = .ok a ∧ readArg slots y = .ok b ∧
      (if b = 0 then AtPhysicalFrame p root notes ⟨q,no,slots⟩
        else AtPhysicalFrame p root notes ⟨q,yes,values slots i j a b⟩) := by
  obtain ⟨pt,st,types,reads,flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have words := wordArgs types reads rfl
  operand_facts at words
  have live := st.retire (.divmod i j x y)
  have data_ := live.facts (args := #[])
  obtain ⟨a,left⟩ := data_.word words.2
  obtain ⟨b,right⟩ := data_.word words.1
  refine ⟨a,b,left,right,?_⟩
  by_cases z : b = 0
  · rw [if_pos z]
    have refuses_ := zero_divisor (x := x) (i := i) (j := j) (right.trans (congrArg Except.ok z))
    apply flow (.refusal (by
      obtain ⟨_, vac⟩ := pt
      cases vac <;> simp only [Typing.refuses,Proc.mayRefuse,refuses_] <;> rfl))
    exact live
  · rw [if_neg z]
    have ran : runOp {} slots {} (.divmod i j x y) = .ok ⟨true,values slots i j a b,{}⟩ := by
      simp [runOp,left,right,z,values,bind,Except.bind,pure,Except.pure]
    exact flow .success (live.simple types.1 reads ran rfl rfl (by simp [Fresh,Operation.lend?]))

theorem room (state : Space vs addr store slots) (kind : Full (vs i)) : Room addr store (vs i) := by
  intro v hit
  have ty : v.ty = .u64 := kind v (by simp [hit])
  obtain ⟨bits,cell,_⟩ := state _ _ hit
  rw [ty] at cell
  exact ⟨ty,bits,cell⟩

theorem outer (state : Space vs addr store slots) (binding : (homes vs).arg x = some t)
    (read : readArg slots x = .ok v) : Outer addr store t v := by
  intro temps
  have value := arg state binding read
  cases x with
  | lit => cases Option.some.inj binding; exact value
  | reg =>
    obtain ⟨p,_,eq⟩ := Option.bind_eq_some.mp binding
    cases Option.some.inj eq
    split <;> simp_all only [↓reduceIte] <;> exact value

theorem saving (state : Space vs addr store slots) (apart : Separate (homes vs) addr i)
    (full : Full (vs i)) (x : UInt64) :
    Space vs addr (save store addr (vs i) x) (slots.set! i (some (.word x))) := by
  cases hit : vs i with
  | none => exact state.skip hit (.word x)
  | some v =>
    have ty : v.ty = .u64 := full v (by simp [hit])
    have written := state.install (v := .word x) apart hit ty rfl
    simpa [save,Renderer.Workers.writeVar,ty,install,representation] using written

end ViveProofs.Renderer.Floating.Flow
