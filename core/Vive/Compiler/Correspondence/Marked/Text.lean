-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History
import Vive.Core.ReferenceFacts
import Vive.Core.IndexedBuffer.Equality

/-! Equality of text reached through host projections reads the byte
ranges in the current memory. The two views may use different regions. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

attribute [local simp] IndexedBuffer.equalBytes_eq

def contents (m : Memory) : Option Value → Option (Array UInt8)
  | some (.byteView v) => (m.regions[v.region]?).map (fun bytes => (bytes.extract v.start (v.start+v.length)).data)
  | _ => none

def equalText (m : Memory) (x y : Option Value) : Option Bool := do
  return (← contents m x) == (← contents m y)

theorem equalText_iff (first : contents m a = some x) (second : contents m b = some y) :
    equalText m a b = some true ↔ x = y := by simp [equalText,first,second]

theorem comparedText (ran : runOp policy slots m (.host (.textEq x y)) = .ok out) :
    equalText m slots[x]! slots[y]! = some out.ok ∧ out.slots = slots ∧ out.mem = m := by
  obtain ⟨⟨_,_⟩,test,done⟩ := Result.bind_ok ran
  obtain ⟨left,one,rest⟩ := Result.bind_ok test
  obtain ⟨right,two,both⟩ := Result.bind_ok rest
  cases both
  cases done
  obtain ⟨a,first,read⟩ := Result.bind_ok one
  split at read <;> try contradiction
  rename_i bytesA atA
  cases read
  obtain ⟨b,second,read⟩ := Result.bind_ok two
  split at read <;> try contradiction
  rename_i bytesB atB
  cases read
  exact ⟨by simp [equalText,contents,readByteView_iff.mp first,readByteView_iff.mp second,atA,atB],rfl,rfl⟩

private theorem loaded {s : Slots} {i : Nat} (hit : contents m s[i]! = some bytes) :
    ∃ (view : ByteView) (source : ByteArray), readByteView s i = .ok view ∧ m.regions[view.region]? = some source ∧
      (source.extract view.start (view.start+view.length)).data = bytes := by
  unfold contents at hit
  split at hit <;> try contradiction
  rename_i view eq
  obtain ⟨source,found,same⟩ := Option.map_eq_some'.mp hit
  exact ⟨view,source,readByteView_iff.mpr eq,found,same⟩

theorem compareTextRun {s : Slots} {x y : Nat} (same : equalText m s[x]! s[y]! = some bit) :
    runOp policy s m (.host (.textEq x y)) = .ok ⟨bit,s,m⟩ := by
  cases one : contents m s[x]! <;> simp [equalText,one] at same
  cases two : contents m s[y]! <;> simp [two] at same
  obtain ⟨_,_,left,r₁,val₁⟩ := loaded one
  obtain ⟨_,_,right,r₂,val₂⟩ := loaded two
  simp [runOp,hostOp,hostResult,left,right,r₁,r₂,val₁,val₂,same,pure,Except.pure,bind,Except.bind]

end Vive.Compiler.Correspondence.Marked

