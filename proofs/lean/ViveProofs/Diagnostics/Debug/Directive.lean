-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Paths
import ViveProofs.Diagnostics.Debug.Quoting

/-! VC-018. Independently read a #line directive and prove that the
    actual native emitter produces the expected local file and row. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.C (quoted)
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
    readDirective ("#line " ++ toString n ++ " " ++ quoted file) = some (file,n) := by
  have fields := number (toString n).data (numeral n).digits (quoted file).data
  simp [readDirective,chars,fields,str,decimal,readPath_quote]

theorem directive (e : Emitter) (enabled : e.debugInfo = some info) (path : String) (pos : n > 0) :
    readDirective (e.directive s!"{path}:{n}") = some (info.sourcePath path,n) := by
  have site : sourceLine? s!"{path}:{n}" = some (path,n) := by simp only [sourceLine,if_neg (Nat.ne_of_gt pos)]
  simp only [Emitter.directive,enabled,site]
  apply read

theorem generated (e : Emitter) (enabled : e.debugInfo = some info) (invalid : sourceLine? location = none) :
    readDirective (e.directive location) = some ("<vive-generated>",1) := by
  simp only [Emitter.directive,enabled,invalid]
  have literal : quoted "<vive-generated>" = "\"<vive-generated>\"" := by
    apply String.ext
    rw [quote]
    decide
  have result := read "<vive-generated>" 1
  rw [literal] at result
  exact result

/-- Valid source coordinates are translated to a local directory.
    Generated locations are attributed to the dedicated synthetic file. -/
def destination (info : DebugInfo) (location : String) :=
  match sourceLine? location with
  | none => ("<vive-generated>",1)
  | some (path,n) => (info.sourcePath path,n)

theorem destination_source (info : DebugInfo) (path : String) (pos : n > 0) :
    destination info s!"{path}:{n}" = (info.sourcePath path,n) := by
  simp only [destination,sourceLine,if_neg (Nat.ne_of_gt pos)]

theorem resolved (e : Emitter) (enabled : e.debugInfo = some info) (location : String) :
    readDirective (e.directive location) = some (destination info location) := by
  cases site : sourceLine? location with
  | none => simpa [destination,site] using generated e enabled site
  | some coord =>
    obtain ⟨path,n⟩ := coord
    simp only [Emitter.directive,enabled,site,destination]
    apply read

theorem nonempty (e : Emitter) (enabled : e.debugInfo = some info) (location : String) :
    (e.directive location).isEmpty = false := by
  have info_ := resolved e enabled location
  cases data : (e.directive location).data with
  | cons c cs =>
    simp only [String.isEmpty,beq_eq_false_iff_ne]
    have h : Text.Suffix (e.directive location) 0 (c::cs) := data ▸ Text.Suffix.start _
    intro empty
    exact Nat.ne_of_gt h.inside (congrArg String.Pos.byteIdx empty)
  | nil => simp [readDirective,data] at info_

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
