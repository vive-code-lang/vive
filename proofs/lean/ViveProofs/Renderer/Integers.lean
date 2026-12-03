-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource
import ViveProofs.Renderer.Plain

/-!
# All fixed-width integer instructions at reachable sites

A matching physical store, writable destination and separation of
other live slots suffice for the generic native emitter. Both emitted
labels, the entire C store and the logical successor follow from the
typed instruction and its mathematical value. Comparisons store their
result as a C boolean, and ordinary assignment uses the declared
integer representation. Refusal preserves the store.
-/

namespace ViveProofs.Renderer.Integers
open Vive.Core Native Reference Reference.Machine Arithmetic
open Vive.C.Scalar
open ScalarC.Plain (resultType)
open Vive.C (label)

variable {e : Emitter} {dst pc yes no : Nat} {op : IntOp} {x y : Arg} {addr : Address} {store : Store}

def effect (addr : Address) (store : Store) (p : Place) (op : IntOp) (yes no : Nat) : Option Int → Exit
  | some n => Plain.effect addr store p (resultType op) (label yes) n
  | none => ⟨label no,store⟩

private theorem checked_result (h : op.fn.checked) : resultType op = .fixed op.dst.rep := by
  unfold resultType
  cases fn : op.fn <;> simp +decide [fn] at h ⊢

private theorem checked_effect (h : op.fn.checked) :
    effect addr store p op yes no v = finish store addr p op.dst.rep (label yes) (label no) v := by
  cases v <;> simp [effect,Plain.effect,finish,written,checked_result h]

theorem reachable (site : e.proc.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (typed : Typing.WellTyped e.graph root notes)
    (here : AtIntegerFrame e.graph root notes ⟨e.proc,pc,slots⟩)
    (live : Encodes (ScalarC.homes e) addr store slots)
    (loc : (ScalarC.homes e).place dst = some out)
    (writable : store (addr out) = some ⟨resultType op,old,true⟩)
    (apart : Apart (ScalarC.homes e) addr slots dst out) :
    ∃ stmt a b,
      Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no mode gate narrow = .ok stmt ∧
      IntegerInputs slots op x y a b ∧
      let value := meaning op a b
      let next := successor ⟨e.proc,pc,slots⟩ op.dst dst yes no value
      let result := effect addr store out op yes no value
      (∀ uses, execText (Statement.plain uses stmt) addr store = some result) ∧
      result.label = label next.pc ∧ Encodes (ScalarC.homes e) addr result.store next.slots ∧
      advance e.graph policy ⟨e.proc,pc,slots⟩ stack mem = .ok (.next next stack mem) ∧
      AtIntegerFrame e.graph root notes next := by
  cases checked : op.fn.checked with
  | true =>
    rw [checked_result checked] at writable
    simp only [checked_effect checked]
    exact IntegerSource.instruction checked site typed here live loc ⟨old,writable⟩ apart
  | false =>
    obtain ⟨_,_,types,_,_⟩ := AtFrame.instruction typed here site IntegerFrame.weaken
    have compatible : ScalarC.Plain.Compatible op := by
      rcases typed_rep types with cast | same
      · rw [cast] at checked; contradiction
      · exact same
    obtain ⟨a,b,inputs,step,_,frame⟩ := reachable_integer (policy := policy) (stack := stack) (mem := mem) typed here site
    obtain ⟨args,src,_⟩ := Operands.operands e x y dst
    obtain ⟨left,right,found⟩ := Renderer.operands src
    cases Option.some.inj (loc.symm.trans found)
    have target (h : op.fn.compares = false) : resultType op = .fixed op.dst.rep := by simp [resultType,h]
    obtain ⟨stmt,n,emit,answer,run⟩ := Plain.compiled (plans := plans) (pc := pc) (yes := yes) (no := no)
      (mode := mode) (gate := gate) (fits32 := narrow) checked compatible src target
      (live.operandIn left inputs.left inputs.ha []) (live.operandIn right inputs.right inputs.hb []) writable
    refine ⟨stmt,a,b,emit,inputs,?_,?_,?_,step,frame⟩
    · simpa only [effect,answer] using run
    · rw [answer]; rfl
    · rw [answer]
      exact live.writeType found apart (meaning_range inputs.valid answer) (resultType op)

end ViveProofs.Renderer.Integers
