-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Paths
import ViveProofs.Diagnostics.Debug.Quoting

/-! VC-018. Independently read a #line directive and prove that the
    actual native emitter produces the expected local file and row. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core Native

def readDirective (text : String) : Option (String × Nat) := do
  let '#' :: 'l' :: 'i' :: 'n' :: 'e' :: ' ' :: cs := text.data | none
  let n ← (cs.takeWhile Char.isDigit).asString.toNat?
  let ' ' :: tail := cs.dropWhile Char.isDigit | none
  return (← readPath tail,n)

private theorem number (ds : List Char) (all : ∀ c ∈ ds, c.isDigit) (tail : List Char) :
    (ds ++ ' '::tail).takeWhile Char.isDigit = ds ∧
      (ds ++ ' '::tail).dropWhile Char.isDigit = ' '::tail := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp all
    simp [first,ih later]

private theorem chars (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

private theorem str (s : String) : s.data.asString = s := rfl

theorem read (file : String) (n : Nat) :
    readDirective ("#line " ++ toString n ++ " " ++ quotePath file) = some (file,n) := by
  have fields := number (toString n).data (numeral n).digits (quotePath file).data
  simp [readDirective,chars,fields,str,decimal,readPath_quote]

theorem directive (e : Emitter) (enabled : e.debugInfo = some info) (path : String) (pos : n > 0) :
    readDirective (e.directive s!"{path}:{n}") = some (info.sourcePath path,n) := by
  have site : sourceLine? s!"{path}:{n}" = some (path,n) := by simp only [sourceLine,if_neg (Nat.ne_of_gt pos)]
  simp only [Emitter.directive,enabled,site]
  apply read

theorem generated (e : Emitter) (enabled : e.debugInfo = some info) (invalid : sourceLine? location = none) :
    readDirective (e.directive location) = some ("<vive-generated>",1) := by
  simp only [Emitter.directive,enabled,invalid]
  have literal : quotePath "<vive-generated>" = "\"<vive-generated>\"" := by
    apply String.ext
    rw [quote]
    decide
  have result := read "<vive-generated>" 1
  rw [literal] at result
  exact result

theorem disabled (e : Emitter) (off : e.debugInfo = none) :
    e.atPC pc statement = statement := by simp [Emitter.atPC,off]

/-- The generated structure carries a separately readable marker for
    the actual checked PC's location and the entire original statement. -/
theorem atPC (e : Emitter) (enabled : e.debugInfo = some info) (found : e.proc.decl.body[pc]? = some line)
    (site : line.location = s!"{path}:{n}") (pos : n > 0) (statement : Vive.C.Statement) :
    ∃ marker, e.atPC pc statement = .located marker statement ∧
      readDirective marker = some (info.sourcePath path,n) := by
  refine ⟨e.directive line.location,?_,?_⟩
  · obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp found
    simp [Emitter.atPC,enabled,getElem!_pos e.proc.decl.body pc bound]
  · rw [site]; exact directive e enabled path pos

end ViveProofs.Diagnostics.Debug
