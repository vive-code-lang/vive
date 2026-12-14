-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Access
import Vive.Compiler.Correspondence.Trace

namespace Vive.Compiler.Correspondence
open Core Reference

private theorem returned (h : Run p policy q pc s m ok out final)
    (fetch : q.code[pc]? = some (.ret k)) : ok = k ∧ out = s ∧ final = m := by
  cases h <;> simp_all

private theorem jumped (h : Run p policy q pc s m ok out final)
    (fetch : q.code[pc]? = some (.jump next)) : Run p policy q next s m ok out final := by
  cases h <;> simp_all

private theorem primitive (h : Run p policy q pc s m ok out final)
    (fetch : q.code[pc]? = some (.step op yes no))
    (prim : ∀ n ts args ws, op ≠ .call n ts args ws) :
    ∃ e, runOp policy s m op = .ok e ∧
      Run p policy q (if e.ok then yes else no) e.slots e.mem ok out final := by
  cases h <;> simp_all <;> exact (prim _ _ _ _ fetch.1.symm).elim

private theorem called (h : Run p policy q pc s m ok out final)
    (fetch : q.code[pc]? = some (.step (.call n [] args []) yes no)) :
    ∃ q' k row after, Machine.findProc p n = .ok q' ∧ q'.decl.nativeLeaf.isNone = true ∧
      Run p policy q' 0 (entrySlots q' (args.map fun i => s[i]!).toArray) m k row after ∧
      Run p policy q (if k then yes else no) (restoreArgs (moveArgs s args) args row) after ok out final := by
  cases h
  case call target local_ found pre body tail =>
    simp only [fetch,Option.some.injEq,IR.Instruction.step.injEq,Operation.call.injEq] at found
    obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩ := found
    simp only [prepare_empty,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at pre
    obtain ⟨rfl,rfl⟩ := pre
    exact ⟨_,_,_,_,target,local_,body,tail⟩
  all_goals simp_all [prepare_empty,runOp,throw]

private theorem failed (stop : Stops q.code result pc shape)
    (models : Models env shape s) (h : Run p policy q pc s m ok out final) :
    ok = false ∧ out[result]! = none ∧ final = m := by
  obtain ⟨rfl,rfl,rfl⟩ := returned h stop.1
  have value := models.get result
  simp [stop.2,Symbol.get] at value
  exact ⟨rfl,value.symm,rfl⟩

private theorem stored (ran : runOp policy s m (.byteStore i a b .u8) = .ok e) :
    ∃ view off value, readByteView s i = .ok view ∧ readArg s a = .ok off ∧ readArg s b = .ok value ∧
      e.slots = s ∧ write m view off value = (e.ok,e.mem) := by
  obtain ⟨view,off,value,r,x,y,slots⟩ := RepeatedStores.store_frame ran
  refine ⟨view,off,value,r,x,y,slots,?_⟩
  rw [RepeatedStores.checked_store r x y] at ran
  cases ran
  have bound : ByteLayout.u8.maxValue = 255 := by decide
  have step : off.toNat + 1 ≤ view.length ↔ off.toNat < view.length := by omega
  by_cases fit : off.toNat < view.length
  · by_cases small : value ≤ 255
    · cases ext : view.external <;> simp [write,ByteLayout.bytes,bound,step,fit,Nat.not_le_of_lt fit,small,UInt64.not_lt.mpr small,ext]
      rfl
    · simp [write,ByteLayout.bytes,bound,small,UInt64.not_le.mp small]
  · simp [write,ByteLayout.bytes,step,fit,Nat.le_of_not_gt fit]

theorem octet (v : ByteView) (m : Memory) (i : Nat) :
    v.wordAt m i .u8 = m.regions[v.region]![v.start+i]!.toUInt64 := by
  simp [ByteView.wordAt, ByteLayout.bytes, ByteLayout.shiftAt, ByteLayout.bigEndian]
  rfl

/-- The physical result at an ordinary exit. A refused primitive leaves
    it vacant. A call can also restore slots from its own exit contract. -/
structure Realization (p : Checked) (policy : RunPolicy) (result : Symbol)
    (actions : List Action) (env : Env) (m : Memory) (ok : Bool) (slot : Option Value) (final : Memory) : Prop where
  evaluation : Evaluation p policy result actions env m ok (if ok then slot else none) final
  callFree : (∀ n args, .call n args ∉ actions) → Evaluation p policy result actions env m ok slot final

protected theorem Realization.done (value : Symbol.get env result = some v) :
    Realization p policy result [] env m true v m :=
  ⟨.done value, fun _ => .done value⟩

protected theorem Realization.refused (step : Performed p policy env m a false outputs after) :
    Realization p policy result (a::rest) env m false none after :=
  ⟨.refused step, fun _ => .refused step⟩

protected theorem Realization.next (head : Performed p policy env m a true outputs after)
    (tail : Realization p policy result rest (env.push outputs) after ok slot final) :
    Realization p policy result (a::rest) env m ok slot final :=
  ⟨.next head tail.evaluation, fun noCalls =>
    .next head (tail.callFree fun n args in_ => noCalls n args (.tail a in_))⟩

theorem Derivation.realizes (summary : Derivation q.code result pc t shape meaning)
    (clock : env.size = t) (inputs : Models env shape s)
    (h : Run p policy q pc s m ok slots final) :
    Realization p policy meaning.result meaning.actions env m ok slots[result]! final := by
  induction summary generalizing env s m with
  | done fetch =>
    obtain ⟨rfl,rfl,rfl⟩ := returned h fetch
    exact .done (inputs.get result)
  | jump fetch _ ih => exact ih clock inputs (jumped h fetch)
  | clear fetch _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    cases ran
    exact ih clock (inputs.put rfl) tail
  | set fetch _ _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    obtain ⟨w,x,eq⟩ := Result.bind_ok ran
    cases eq
    exact ih clock (inputs.put (inputs.word x)) tail
  | divide fetch _ stop _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    obtain ⟨u,x,more⟩ := Result.bind_ok ran
    obtain ⟨v,y,eq⟩ := Result.bind_ok more
    have divided := Performed.divide (p := p) (policy := policy) (m := m) (inputs.word x) (inputs.word y)
    dsimp only at eq
    split at eq <;> cases eq
    · rename_i zero
      simp [bne,zero] at divided
      obtain ⟨rfl,empty,rfl⟩ := failed stop inputs tail
      rw [empty]
      exact .refused divided
    · rename_i nonzero
      simp [bne,nonzero] at divided
      refine .next divided (ih (by simp [clock]) ?_ tail)
      exact ((inputs.push _).put (by simp [Symbol.get,←clock])).put (by simp [Symbol.get,←clock])
  | binary fetch _ _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    obtain ⟨u,x,more⟩ := Result.bind_ok ran
    obtain ⟨v,y,eq⟩ := Result.bind_ok more
    cases eq
    refine .next (.binary (inputs.word x) (inputs.word y)) (ih (by simp [clock]) ?_ tail)
    exact (inputs.push _).put (by simp [Symbol.get,←clock])
  | test fetch reads stop _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    obtain ⟨u,x,more⟩ := Result.bind_ok ran
    obtain ⟨v,y,eq⟩ := Result.bind_ok more
    cases eq
    rename_i cmp moreProof
    have tested := Performed.test (p := p) (policy := policy) (m := m) (cmp := cmp)
      (inputs.word x) (inputs.word y)
    cases passed : cmp.eval u v <;> simp [passed] at tail tested
    · obtain ⟨rfl,empty,rfl⟩ := failed stop inputs tail
      rw [empty]
      exact .refused tested
    · exact .next tested (ih (by simp [clock]) (inputs.push _) tail)
  | load fetch stop _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    obtain ⟨view,r,more⟩ := Result.bind_ok ran
    obtain ⟨off,x,eq⟩ := Result.bind_ok more
    have loaded := Performed.load (p := p) (policy := policy) (m := m) (inputs.view r) (inputs.word x)
    simp only [bind,Except.bind,pure,Except.pure] at eq
    split at eq
    · cases eq
      have past : ¬off.toNat < view.length := by simp [ByteLayout.bytes] at *; omega
      simp only [past,decide_false] at loaded
      obtain ⟨rfl,empty,rfl⟩ := failed stop inputs tail
      rw [empty]
      exact .refused loaded
    · cases eq
      have within : off.toNat < view.length := by simp [ByteLayout.bytes] at *; omega
      simp only [within,decide_true] at loaded
      refine .next loaded (ih (by simp [clock]) ?_ tail)
      exact (inputs.push _).put (by simp [Symbol.get,←clock,octet])
  | store fetch stop _ ih =>
    obtain ⟨e,ran,tail⟩ := primitive h fetch (by simp)
    obtain ⟨_,_,_,r,x,y,unchanged,store⟩ := stored ran
    have written := Performed.store (p := p) (policy := policy) (inputs.view r) (inputs.word x) (inputs.word y) store
    cases passed : e.ok <;> simp only [unchanged,passed,Bool.false_eq_true,↓reduceIte] at tail written
    · obtain ⟨rfl,empty,rfl⟩ := failed stop inputs tail
      rw [empty]
      exact .refused written
    · exact .next written (ih (by simp [clock]) (inputs.push _) tail)
  | call fetch stop proof ih =>
    rename_i args
    obtain ⟨_,answer,row,after,target,local_,body,tail⟩ := called h fetch
    rw [←inputs.gather] at body
    have invoked := Performed.call target local_ body
    have resume := inputs.restore args row
    rw [clock] at resume
    cases answer
    · obtain ⟨rfl,_,rfl⟩ := returned tail stop
      exact ⟨.refused invoked,fun noCalls => (noCalls _ _ (.head _)).elim⟩
    · exact .next invoked (ih (by simp [clock]) resume tail)

/-- Any ordinary run realizes the same argument values, guards, order of
    reads, writes and calls, final result and final memory. -/
theorem Derivation.sound (summary : Derivation q.code result pc t shape meaning)
    (clock : env.size = t) (inputs : Models env shape s)
    (h : Run p policy q pc s m ok slots final) :
    Evaluation p policy meaning.result meaning.actions env m ok (if ok then slots[result]! else none) final :=
  (summary.realizes clock inputs h).evaluation

end Vive.Compiler.Correspondence
