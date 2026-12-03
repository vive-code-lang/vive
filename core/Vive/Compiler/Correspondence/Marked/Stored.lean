-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Vacant
import Vive.Compiler.Correspondence.Marked.Product

/-!
# A stored provider alternative

The physical tag is the first word of a nominal record. A consuming
case moves its payload into previously vacant homes. The symbolic
projection for each field refers to the actual provider reply. A short
payload leaves the remaining vacant slots empty.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def Registers.project (regs : Registers) (parent : Atom) : List Nat → Nat → Option Registers
  | [], _ => some regs
  | dst :: rest, index =>
    if regs[dst]! = .vacant then
      Registers.project (regs.set! dst (parent.member index)) parent rest (index+1)
    else none

private theorem Agrees.project (agree : Agrees env regs slots)
    (checked : Registers.project regs parent fields index = some next)
    (valid : ∀ i, Atom.value env (parent.member (index+i)) = payload[i]?) :
    Agrees env next ((fields.zip payload).foldl (fun s (i,v) => s.set! i (some v)) slots) := by
  induction fields generalizing regs slots payload index with
  | nil => cases checked; exact agree
  | cons dst fields ih =>
    simp only [Registers.project] at checked
    split at checked <;> try contradiction
    rename_i vacant
    have first := valid 0
    have later := fun i => valid (i+1)
    cases payload with
    | nil =>
      have empty : slots[dst]! = none := by rw [← agree.value, vacant]; rfl
      have got := ih (payload := []) (agree.same (by rw [empty]; exact first)) checked (by
        intro i
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later i)
      simpa using got
    | cons v rest =>
      apply ih (payload := rest) (agree.put first dst) checked
      intro i
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later i

def Registers.unpack (regs : Registers) (src : Nat) (fields : List Nat) :=
  Registers.project (regs.set! src .vacant) regs[src]! fields 0

theorem Agrees.unpack (agree : Agrees env regs s) (projected : regs.unpack src fields = some after)
    (ran : runOp policy s m (.unpack src fields) = .ok out) :
    out.ok = true ∧ Agrees env after out.slots := by
  obtain ⟨v,used,rest⟩ := Result.bind_ok ran
  cases v <;> try contradiction
  cases rest
  refine ⟨rfl,(agree.clear src).project projected ?_⟩
  intro i
  simpa using Atom.member_value (agree.live used) i

def Test.tag (parent : Atom) (tag : Nat) := Test.mk .eq (parent.member 0) (.literal tag.toUInt64)

def Registers.matchCase (regs : Registers) (src tag : Nat) (fields : List Nat) : Option (Test × Registers) := do
  if tag ≥ 2^64 then none
  let parent := regs[src]!
  let opened ← Registers.project (regs.set! src .vacant) parent fields 1
  return (Test.tag parent tag, opened)

theorem Agrees.matchCase (agree : Agrees env regs slots)
    (checked : Registers.matchCase regs src tag fields = some (pred,next))
    (ran : runOp policy slots m (.caseOf src tag fields false) = .ok out) :
    pred.value env = some out.ok ∧ Agrees env (if out.ok then next else regs) out.slots := by
  unfold Registers.matchCase at checked
  split at checked <;> try contradiction
  rename_i fits
  cases proj : Registers.project (regs.set! src .vacant) regs[src]! fields 1 <;> simp only [proj,bind,Option.bind,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at checked
  obtain ⟨rfl,rfl⟩ := checked
  obtain ⟨pair, read, done⟩ := Result.bind_ok ran
  obtain ⟨v, used, alt⟩ := Result.bind_ok read
  simp only [Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at alt
  split at alt
  · rename_i active values
    cases alt
    have test : (Test.tag regs[src]! tag).value env = some (decide (active.toNat = tag)) := by
      have n : tag.toUInt64.toNat = tag := Nat.mod_eq_of_lt (by omega)
      have eq : active = tag.toUInt64 ↔ active.toNat = tag := by rw [← UInt64.toNat_inj,n]
      simp [Test.tag,Test.value,Atom.word?,Atom.value,Atom.member_value (agree.live used),IR.Cmp.eval]
      apply Bool.eq_iff_iff.mpr
      simpa using eq
    by_cases same : active.toNat = tag <;> simp [same] at test <;> simp [same,pure,Except.pure] at done <;> cases done
    · refine ⟨test,(agree.clear src).project proj ?_⟩
      intro i
      simp [Atom.member_value (agree.live used),Nat.add_comm]
    · exact ⟨test,agree⟩
  · contradiction

end Vive.Compiler.Correspondence.Marked
