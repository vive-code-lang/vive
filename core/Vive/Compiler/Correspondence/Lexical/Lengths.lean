-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Pins
import Vive.Compiler.Correspondence.Lexical.ProjectionPlan

/-! An earlier length request refers to the same descriptor throughout
    the call. The two checked endpoints establish a natural interval
    and the physical start and count reproduce that interval. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

private def below (f : Facts) (x y : Term) : Option (PLift (f.entails ⟨.atMost,x,y⟩)) :=
  match f.prove ⟨.atMost,x,y⟩ with
  | some h => some h
  | none => match x with
    | .select r a b l k => do
      let test : Test := ⟨r,a,b⟩
      let yes ← (f.insert test).prove ⟨.atMost,l,y⟩
      let no ← (f.insert test.other).prove ⟨.atMost,k,y⟩
      return ⟨fun v hv => by
        by_cases compare : test.holds v
        · change r.holds (a.eval v).toNat (b.eval v).toNat at compare
          have h := yes.down v (Facts.add hv compare)
          simpa [Test.holds,Term.eval,compare] using h
        · have h := no.down v (Facts.add hv (test.holds_other.mpr compare))
          change ¬r.holds (a.eval v).toNat (b.eval v).toNat at compare
          simpa [Test.holds,Term.eval,compare] using h⟩
    | _ => none

private def enough (f : Facts) (name : String) (end_ : Term) : (ms : Measures) →
    Result (PLift (∀ (v : Valuation) d, f.holds v → ms.valid v → v.roots name = some d → (end_.eval v).toNat ≤ d.size))
  | [] => .error s!"missing bound for '{name}'"
  | (n,t)::ms => do
    if eq : n = name then
      if let some order := below f end_ t then
        return ⟨fun v d facts ok seen => by
          obtain ⟨x,get,word⟩ := ok (n,t) (by simp)
          rw [eq,seen] at get
          cases Option.some.inj get
          have le : (end_.eval v).toNat ≤ (t.eval v).toNat := order.down v facts
          rw [word] at le
          exact Nat.le_trans le (Nat.mod_le d.size (2^64))⟩
    let tail ← enough f name end_ ms
    return ⟨fun v d facts valid => tail.down v d facts (List.forall_mem_cons.mp valid).2⟩

def State.interval (s : State) (root : String) (lo hi : Term) :
    Result (PLift (∀ {v slots width d}, s.Valid v slots width → v.roots root = some d →
      (lo.eval v).toNat ≤ (hi.eval v).toNat ∧ (hi.eval v).toNat ≤ d.size)) := do
  let some order := s.facts.prove ⟨.atMost,lo,hi⟩ | throw "unproved endpoint order"
  let bound ← enough s.facts root hi s.sizes
  return ⟨fun {v} _ _ _ seen eq => ⟨order.down v seen.facts,bound.down v _ seen.facts seen.measured eq⟩⟩

theorem interval_count (lo hi : Term) (le : (lo.eval v).toNat ≤ (hi.eval v).toNat) :
    ((Term.binary .sub hi lo).eval v).toNat = (hi.eval v).toNat - (lo.eval v).toNat := by
  rw [Term.eval_binary,Bin.eval,UInt64.toNat_sub_of_le _ _ le]

def State.byteWindow (s : State) (root : String) (src : Nat) (lo hi : Term) (w : CallWindow) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → ∃ b child, v.roots root = some (.bytes b) ∧
      (lo.eval v).toNat ≤ (hi.eval v).toNat ∧
      b.window (lo.eval v).toNat ((hi.eval v).toNat - (lo.eval v).toNat) = some child ∧
      readByteView slots src = .ok b ∧ WindowSlice slots w b child)) := do
  let port ← s.readBytes root src
  let span ← s.interval root lo hi
  let start ← s.readOperand w.start lo
  let count ← s.readOperand w.count (.binary .sub hi lo)
  return ⟨fun {v} _ _ seen => by
    obtain ⟨b,get,read⟩ := port.down seen
    obtain ⟨ord,fit⟩ := span.down seen get
    change (hi.eval v).toNat ≤ b.length at fit
    have room : ∃ child, b.window (lo.eval v).toNat ((hi.eval v).toNat - (lo.eval v).toNat) = some child := by
      unfold ByteView.window
      split <;> first | omega | exact ⟨_,rfl⟩
    obtain ⟨child,win⟩ := room
    refine ⟨b,child,get,ord,win,?_,_,_,start.down seen,count.down seen,?_⟩
    · simp [readByteView,read,bind,Except.bind,pure,Except.pure]
    · rwa [interval_count lo hi ord]⟩

end Vive.Compiler.Correspondence.Lexical
