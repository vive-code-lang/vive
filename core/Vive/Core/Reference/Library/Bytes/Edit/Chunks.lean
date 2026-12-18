-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Kernel

/-! The word loop and tail share both cursors. A final packed
    exchange may cross the middle. The remaining budget saturates at zero. -/
namespace Vive.Core.Reference.Library.Bytes.Edit.Loop
open Adapter
open Reverse (Stage width)

private def result (p : Checked) (proc : CheckedProc) (l : Layout) (fixed rate : Nat)
    (r : Request) (m : Memory) (i : Nat) (saved : Slots) :=
  Returns p r.policy (fixed + rate*(units .reverse r.v-i))
    (work proc l .reverse r i saved) m true (output .reverse r) (final .reverse r)

private theorem rounds (step : lap p proc .reverse l (.batch w true) 0 rate)
    (stop : ∀ d : Point .reverse (.batch w false), Stage d.r.v d.r.m d.m d.i →
      result p proc l fixed rate d.r d.m d.i d.saved)
    (s : Stage r.v r.m m i) (small : 2*i ≤ r.v.length+8) (saved : Slots) :
    result p proc l fixed rate r m i saved := by
  generalize n : units .reverse r.v-i = steps
  induction steps using Nat.strongRecOn generalizing i m saved with | ind k ih =>
    by_cases more : i+minimum w ≤ r.v.length-i
    · let d : Point .reverse (.batch w true) := ⟨r,m,i,saved,rfl,small,decide_eq_true more⟩
      have ok : 0 < width w ∧ width w ≤ minimum w ∧ minimum w ≤ 8 := by cases w <;> decide
      have lt : units .reverse r.v - (i + width w) < k := by simp only [units] at *;omega
      obtain ⟨next,go⟩ := step d
      have advance := s.exchange (chunk:=w) (r.valid.nonempty (i:=i) (by omega)) r.external (by omega)
      have tail := ih _ lt advance (by omega) next rfl
      have use := Nat.mul_le_mul_left rate (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ,←n] at use
      exact (go tail).extend (by omega)
    · exact stop ⟨r,m,i,saved,rfl,small,decide_eq_false more⟩ s

private abbrev Tail := {w : Reverse.Chunk // minimum w = 2}

private theorem last (w : Tail) (d : Point .reverse (.batch w.val false)) (s : Stage d.r.v d.r.m d.m d.i) :
    d.m = final .reverse d.r := by
  apply Edited.unique _ (edited .reverse d.r)
  have done := of_decide_eq_false d.path.2.2
  rw [w.property] at done
  exact s.finish (by omega)

private def admit (p : Checked) (proc : CheckedProc) (l t : Layout) (w : Tail)
    (begin : Landing (world (q:=.reverse) (t:=.enter)) p proc (entry world proc (frame .reverse .vacant)) 0 l.pc l.first 0) :
    Option (Implementation (spec .reverse) p proc) := do
  let x ← lap? p proc .reverse l (.batch .word true)
  let y ← lap? p proc .reverse t (.batch w.val true)
  let gap ← (reader p .reverse (.batch .word false)).segment? proc l.pc t.pc (l.current .reverse)
  let bridge ← gap.land? (t.current .reverse)
  let end_ ← (reader p .reverse (.batch w.val false)).from? proc t.pc (t.current .reverse) 0
  let stop ← end_.finish? true (frame .reverse (num .size))
  let rate := max x.cost.fixed y.cost.fixed
  return ⟨⟨begin.cost.fixed+bridge.cost.fixed+stop.cost.fixed,rate⟩,fun r => by
    have final_ (d : Point .reverse (.batch w.val false)) (s : Stage d.r.v d.r.m d.m d.i) :
        result p proc t stop.cost.fixed rate d.r d.m d.i d.saved := by
      have h := stop.runs d
      simp only [site,Layout.atIndex] at h
      unfold result
      rw [←last w d s]
      exact h.extend (Nat.le_add_right ..)
    have follow (d : Point .reverse (.batch .word false)) (s : Stage d.r.v d.r.m d.m d.i) :
        result p proc l (bridge.cost.fixed+stop.cost.fixed) rate d.r d.m d.i d.saved := by
      obtain ⟨next,go⟩ := bridge.reaches d
      have loc : ((world d).withSaved next).slots (t.current .reverse) = t.active .reverse d.r d.i next := by
        rw [Layout.current,Layout.state,Env.put,Env.put,Layout.fields];rfl
      simp only [site,Layout.atIndex,loc] at go
      have run := rounds (y.proves 0 rate (Nat.le_max_right ..)) final_ s d.path.2.1 next
      unfold result;rw [Nat.add_assoc];exact go run
    let d := enter .reverse r #[]
    obtain ⟨saved,go⟩ := begin.reaches d
    simp only [entry,d,Layout.entry] at go
    have run := rounds (x.proves 0 rate (Nat.le_max_left ..)) follow (r:=r) Stage.start (by omega) saved
    simp only [result,Nat.sub_zero,Nat.add_assoc] at run
    simp only [Call.runs,spec,Cost.bound,Nat.add_assoc]
    exact go run⟩

private def start? (p : Checked) (proc : CheckedProc) (low high pc tail : Nat) : Option (Implementation (spec .reverse) p proc) := do
  let pre ← (reader p .reverse .enter).prelude? proc pc (frame .reverse .vacant)
  let state := (pre.out.set! low (num .low)).set! high (num .high)
  let a ← (reader p .reverse (.batch .word true)).segment? proc pc pc state (again:=true)
  ([⟨.pair,rfl⟩,⟨.byte,rfl⟩] : List Tail).findSome? fun w => do
    let b ← (reader p .reverse (.batch w.val true)).segment? proc tail tail state (again:=true)
    let l := layout pc low high pre.out [a.out,b.out]
    let t := {l with pc:=tail}
    let begin ← pre.land? l.first
    admit p proc l t w begin

def packed? (p : Checked) (proc : CheckedProc) : Option (Implementation (spec .reverse) p proc) := do
  let low ← proc.code.findSome? fun | .step (.byteLoad _ _ (.reg i) .u64le) .. => some i | _ => none
  let high ← proc.code.findSome? fun | .step (.byteLoad _ _ (.reg i) .u64be) .. => some i | _ => none
  let [pc,tail] := proc.code.toList.filterMap (fun | .jump i => some i | _ => none) | none
  start? p proc low high pc tail

end Vive.Core.Reference.Library.Bytes.Edit.Loop
