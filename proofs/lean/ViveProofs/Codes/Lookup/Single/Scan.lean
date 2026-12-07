-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Hash

/-! The equality loop advances over the candidate's bytes. Its two
    cursors remain at the same displacement from their initial values. -/
namespace ViveProofs.Codes.Lookup.Single
open Vive.Core Reference

def Layout.result (t : Layout p byLength) (row : UInt64) (xs : List UInt8) (pos : Nat) :=
  if t.suffix row xs pos then some (t.tag row) else none

theorem Layout.done_ (t : Layout p byLength) (row xs) : t.result row xs xs.length = some (t.tag row) := by
  have : t.suffix row xs xs.length := by intro j h1 h2; omega
  simp [Layout.result,this]

theorem Layout.step (t : Layout p byLength) (row xs) (h : i < xs.length) :
    t.result row xs i = if t.names.words[(t.start row).toNat+i]? = some xs[i]!.toUInt64
      then t.result row xs (i+1) else none := by
  have eq : t.suffix row xs i ↔ t.names.words[(t.start row).toNat+i]? = some xs[i]!.toUInt64 ∧ t.suffix row xs (i+1) := by
    constructor
    · intro same
      exact ⟨same _ h (by omega), fun j hj lo => same j hj (by omega)⟩
    · rintro ⟨first,tail⟩ j hj lo
      by_cases now : j = i
      · subst j; exact first
      · exact tail j hj (by omega)
  unfold Layout.result
  by_cases same : t.names.words[(t.start row).toNat+i]? = some xs[i]!.toUInt64 <;> simp only [eq,same,true_and,false_and,↓reduceIte]

def scanning (byLength : Bool) (s : Locals) (row : UInt64) (start n i : Nat) :=
  (((s.put (temp byLength 6) row).put 12 (start+i).toUInt64).put 13 (start+n).toUInt64).put 14 i.toUInt64

variable (k : Kernel p q byLength) (a : Input)

theorem Kernel.publish (row : UInt64) (s : Locals) : Ends k a (k.confirmPC 19) (s.put (k.reg 6) row) (some (k.toLayout.tag row)) := by
  cases byLength
  all_goals
    let shifted := row >>> (k.shape.lengthBits.toUInt64 % 64)
    let after := slots k.mode a ((s.put (k.reg 6) row).put (k.reg 4) shifted)
    let out := after.set! 1 (Library.word (k.toLayout.tag row))
    refine k.write (k.finishAt 19) (k.reg 4) shifted rfl ?_
    have write : runOp a.policy after a.mem (.bin .band 1 (.reg (k.reg 4)) (.lit k.toLayout.tagMask)) =
      .ok ⟨true,out,a.mem⟩ := rfl
    exact ⟨2,out,(Library.step (k.finishAt 20) write).trans (Library.ret (k.finishAt 21)),rfl⟩

theorem Kernel.byte (site : q.code[pc]? = some (.step (.byteLoad dst 0 arg .u8) next (refused k.mode)))
    (j : Nat) (pos : readArg (slots k.mode a s) arg = .ok j.toUInt64) (bound : j < a.len)
    (write : ∀ w, (slots k.mode a s).set! dst (Library.word w) = slots k.mode a (s.put dst w))
    (rest : Ends k a next (s.put dst a.data[j]!.toUInt64) val) :
    Ends k a pc s val := by
  apply k.write site dst _ _ rest
  rw [Library.Bytes.load a.sized bound (show readByteView (slots k.mode a s) 0 = .ok a.view from by cases byLength <;> rfl) pos]
  unfold Input.data
  rw [contents_at bound,write]

private theorem Kernel.advance (row : UInt64) (i : Nat)
    (next : ∀ s, Ends k a (k.confirmPC 10) (scanning k.mode s row (k.toLayout.start row).toNat a.len (i+1)) value)
    (s : Locals) : Ends k a (k.confirmPC 16) (scanning k.mode s row (k.toLayout.start row).toNat a.len i) value := by
  cases byLength
  all_goals
    let base := (k.toLayout.start row).toNat
    let pos := (base+i).toUInt64
    refine k.write (k.finishAt 16) 14 (i+1).toUInt64 ?_ ?_
    · rw [show (i+1).toUInt64 = i.toUInt64+1 from UInt64.ofNat_add ..]
      rfl
    refine k.write (k.finishAt 17) 12 (base+(i+1)).toUInt64 ?_ ?_
    · rw [←Nat.add_assoc,show (base+i+1).toUInt64 = pos+1 from UInt64.ofNat_add ..]
      rfl
    refine k.jump (k.finishAt 18) ?_
    exact k.rebase a next rfl

private theorem Kernel.compareStep (row : UInt64) (bound : (k.toLayout.start row).toNat + a.len < UInt64.size)
    (i : Nat) (le : i ≤ a.len)
    (next : i < a.len → ∀ s, Ends k a (k.confirmPC 10) (scanning k.mode s row (k.toLayout.start row).toNat a.len (i+1)) (k.toLayout.result row a.data (i+1)))
    (s : Locals) :
    Ends k a (k.confirmPC 10) (scanning k.mode s row (k.toLayout.start row).toNat a.len i) (k.toLayout.result row a.data i) := by
  cases byLength
  all_goals
    let t := k.toLayout
    let base := (t.start row).toNat
    let pos := (base+i).toUInt64
    let limit := (base+a.len).toUInt64
    have hs : base + a.len < UInt64.size := bound
    have hp : pos.toNat = base + i := UInt64.toNat_ofNat_of_lt' (by omega)
    have he : limit.toNat = base + a.len := UInt64.toNat_ofNat_of_lt' hs
    have len : a.data.length = a.len := by simp [Input.data]
    refine k.test (k.finishAt 10) (decide (pos < limit)) rfl ?_
    by_cases more : i < a.len
    · have test : pos < limit := by rw [UInt64.lt_iff_toNat_lt,hp,he]; omega
      simp only [test,decide_true,↓reduceIte]
      let first := a.data[i]!.toUInt64
      have route := t.step row a.data (i := i) (by omega)
      change t.result row a.data i = (if k.names.words[base+i]? = some first then t.result row a.data (i+1) else none) at route
      rw [←hp] at route
      refine k.byte a (k.finishAt 11) i rfl more (fun _ => rfl) ?_
      refine k.write (k.finishAt 12) (k.reg 7) pos rfl ?_
      refine k.access k.names (k.finishAt 13) pos rfl (fun _ => rfl) ?_ ?_
      rotate_left
      · intro absent
        rw [route,absent]
        rfl
      intro observed found
      refine k.write (k.finishAt 14) (k.reg 3) observed rfl ?_
      refine k.require a (k.finishAt 15) (first = observed) rfl ?_ ?_
      · intro diff
        rw [route,found]
        simp [Ne.symm diff]
      intro same
      rw [route,found,same,if_pos rfl]
      exact k.rebase a (k.advance a row i (next more)) rfl
    · have test : ¬pos < limit := by rw [UInt64.lt_iff_toNat_lt,hp,he]; omega
      simp only [test,decide_false,Bool.false_eq_true,↓reduceIte]
      have done_ := t.done_ row a.data
      have eq : a.data.length = i := by omega
      rw [eq] at done_
      rw [done_]
      exact k.rebase a (k.publish a row) rfl

theorem Kernel.compare (row : UInt64) (bound : (k.toLayout.start row).toNat + a.len < UInt64.size)
    (i : Nat) (le : i ≤ a.len) (s : Locals) :
    Ends k a (k.confirmPC 10) (scanning k.mode s row (k.toLayout.start row).toNat a.len i) (k.toLayout.result row a.data i) := by
  refine k.compareStep a row bound i le ?_ s
  intro more
  exact compare row bound (i+1) (by omega)
termination_by a.len - i

end ViveProofs.Codes.Lookup.Single
