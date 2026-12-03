-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History

/-! Equality of text reached through host projections reads the byte
ranges in the current memory. The two views may use different regions. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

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
  exact ⟨by simp [equalText,contents,view_slot first,view_slot second,atA,atB],rfl,rfl⟩

end Vive.Compiler.Correspondence.Marked

