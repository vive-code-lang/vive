-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Portable

/-! The optional memcpy arm is guarded by the matching runtime
    byte-order macro. The fallback consumes the complete portable body. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

open Text.Fields (strip strip_append number number_prefix)

inductive Form where | load | store
  deriving DecidableEq, Repr

private def macroName (big : Bool) := if big then "VV_BIG_WORD" else "VV_LITTLE_WORD"
private def header (big : Bool) := "#ifdef " ++ macroName big

private def bits (w : Width) := toString (w.bytes*8)
private def cType (w : Width) := "uint" ++ bits w ++ "_t"
private def convert (w : Word) (value : String) := macroName w.big ++ "(" ++ bits w.width ++ ", " ++ value ++ ")"

private def declaration (f : Form) (w : Word) : String :=
  match f with
  | .load => "    " ++ cType w.width ++ " in_element;"
  | .store => "    " ++ cType w.width ++ " out_element = " ++
      convert w ("(" ++ cType w.width ++ ")value") ++ ";"

/-- The complete guarded copy through a correctly typed local. -/
private def operation (f : Form) (w : Word) (addr : String) : List String :=
  match f with
  | .load => ["    (memcpy)(&in_element, " ++ addr ++ ", sizeof in_element);",
    "    uint64_t value = " ++ convert w "in_element" ++ ";"]
  | .store => ["    (memcpy)(" ++ addr ++ ", &out_element, sizeof out_element);"]

def conditional (form : Form) (addr : String) (alt : Option Word) (rows : List String) : List String :=
  match alt with
  | none => rows
  | some w => header w.big :: declaration form w :: operation form w addr ++ ["#else"] ++ rows ++ ["#endif"]

private def wordType? (src : String) : Option Width := do
  let rest ← strip "    uint".toList src.toList
  let (width,_) ← number '_' rest
  match width with
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

private def selection? (src : String) :=
  if src == "#ifdef VV_LITTLE_WORD" then some false else if src == "#ifdef VV_BIG_WORD" then some true else none

def splitProgram (form : Form) (addr : String) : List String → Option (Option Word × List String)
  | [] => none
  | head::rest => do
    if head.toList.head? != some '#' then return (none,head :: rest)
    let big ← selection? head
    let decl :: tail := rest | none
    let w := Word.mk (← wordType? decl) big
    guard (decl == declaration form w)
    let native := operation form w addr ++ ["#else"]
    guard (decide (native <+: tail))
    let fallback := tail.drop native.length
    guard (fallback.getLast? == some "#endif")
    return (some w,fallback.dropLast)

private theorem chars (a b : String) : (a++b).toList = a.toList ++ b.toList := rfl

private theorem recognized (f : Form) (w : Word) : wordType? (declaration f w) = some w.width := by
  obtain ⟨suffix,h⟩ : ∃ suffix, (declaration f w).toList =
      "    uint".toList ++ ((toString (w.width.bytes*8)).toList ++ '_' :: suffix) := by
    cases f <;> simp only [declaration,cType,bits,chars,List.append_assoc] <;> exact ⟨_,rfl⟩
  have ok := number_prefix (stop := '_') (by decide) (w.width.bytes*8) suffix
  simp only [wordType?,h,strip_append,Option.bind_eq_bind,Option.some_bind,ok]
  cases w.width <;> rfl

theorem split_conditional (f : Form) (addr : String) (alt : Option Word)
    (fresh : ∃ h t, rows = h :: t ∧ h.toList.head? = some ' ') :
    splitProgram f addr (conditional f addr alt rows) = some (alt,rows) := by
  cases alt with
  | none =>
    obtain ⟨h,t,rfl,sp⟩ := fresh
    simp only [conditional,splitProgram,sp]
    rfl
  | some w =>
    have initial : ((header w.big).toList.head? != some '#') = false := by rfl
    have select : selection? (header w.big) = some w.big := by cases w.big <;> decide
    let pre := operation f w addr ++ ["#else"]
    have start : decide (pre <+: (pre ++ (rows ++ ["#endif"]))) = true := decide_eq_true ⟨_,rfl⟩
    change splitProgram f addr (header w.big :: declaration f w :: ((pre ++ rows) ++ ["#endif"])) = _
    simp only [splitProgram,initial,Bool.false_eq_true,ite_false,select,recognized,
      Option.bind_eq_bind,Option.some_bind,beq_self_eq_true]
    rw [List.append_assoc pre rows ["#endif"]]
    change (do
      guard true
      guard (decide (pre <+: (pre ++ (rows ++ ["#endif"]))))
      let after := (pre ++ (rows ++ ["#endif"])).drop pre.length
      guard (after.getLast? == some "#endif")
      pure (some w,after.dropLast)) = some (some w, rows)
    simp [start,guard]

end ViveProofs.Renderer.ByteIO
