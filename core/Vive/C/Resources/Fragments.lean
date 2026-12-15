-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Headers
import Vive.C.Mapped.Declarations
import Vive.C.Resources.Types
import Vive.Core.Native.CSignatures
import Vive.Source.Rows

/-! Locate declarations in mixed sections with object layout checks.
The object reader recognizes the guard and its layout checks before its typedef enters the token stream. -/
namespace Vive.C.Resources

private def header := "#include \"host_owned_storage.h\""

private def joinLines := String.intercalate "\n"

private def unguard (block : Objects.Declarations.Group) :=
  [joinLines (block.lines.take 2),joinLines block.typedef,joinLines (block.lines.drop (2+block.typedef.length))]

private def counts (rev : List Nat) : Nat → List Char → Option (List Nat)
  | _,[] => some rev.reverse
  | n+1,s => do
    let (len,'_' :: tail) := s.span Char.isDigit | none
    let width ← (String.mk len).toNat?
    let k ← (String.mk (tail.take width)).toNat?
    counts (k::rev) n (tail.drop width)
  | 0,_ => none

/-- Empty arms have no C members. Recover the full list of arm sizes
    from the guard and match the stored arms against the typedef. -/
private def variantKey (start : String) (ts : Scalar.Tokens) : Option String := do
  let (name,t) ← typedef ts
  let rows ← match t with
    | .tagged _ rows => some rows
    | .nullable row => some [row]
    | _ => none
  let fields := Identifier.sequence rows.flatten
  let head := Core.Native.recordGuard name ["variant"]
  let body := (start.drop ("#ifndef ".length + head.length)).dropRight fields.length
  let n :: widths ← counts [] body.length body.toList | none
  guard (widths.length == n && widths.filter (· != 0) == rows.map List.length)
  return head ++ Identifier.sequence ((n :: widths).map toString) ++ fields

/-- Private records use positional fields, a declared alignment and
    the ordered C types. Keep both directives and the entire typedef. -/
private def privateRecord (rows : List String) : Option (List String × List String) := do
  let start :: define_ :: rest := rows | none
  let (body,"#endif" :: tail) := rest.span (· != "#endif") | none
  let decl := joinLines body
  let tokens ← Scalar.Lexer.tokenize decl
  let key ← if let .name "__extension__" :: ts := tokens then variantKey start ts else do
    let (.record align fs,name) ← Objects.Declarations.Parser.form tokens | none
    guard (fs.zipIdx.all fun (f,i) => f.name == memberName i)
    pure (Core.Native.recordGuard name (toString align :: fs.map (·.type_)))
  guard (start == "#ifndef " ++ key && define_ == "#define " ++ key)
  return ([joinLines [start,define_],decl,"#endif"],tail)

private def partition : Nat → List String → Option (List String)
  | _,[] => some []
  | fuel+1,rows => do
    let (plain,rest) := rows.span fun line => !line.trim.startsWith "#"
    let before := if plain.isEmpty then [] else [joinLines plain]
    let next :: tail := rest | return before
    if next = header then return before ++ [next] ++ (← partition fuel tail)
    -- Keep provider prototypes between the object declarations and destructors.
    if let "#ifdef __cplusplus" :: "extern \"C\" {" :: "#endif" :: body := rest then
      let (providers,"#ifdef __cplusplus" :: "}" :: "#endif" :: tail) :=
        body.span (· != "#ifdef __cplusplus") | none
      return before ++ [joinLines (rest.take (providers.length+6))] ++ (← partition fuel tail)
    if next.startsWith "#ifndef VIVE_DECL_" then
      discard <| Mapped.Declarations.parse rest
      let (decl,"#endif" :: tail) := rest.span (· != "#endif") | none
      return before ++ [joinLines (decl ++ ["#endif"])] ++ (← partition fuel tail)
    if next.startsWith "#ifndef VV_DEFINED_" then
      let (decl,tail) ← privateRecord rest
      return before ++ decl ++ (← partition fuel tail)
    let (block,tail) ← Objects.Declarations.group rest
    let (form,name) ← block.shape
    -- Private arrays carry their element type and count in the key.
    unless (form matches .array ..) && block.checks.isEmpty do
      discard <| Objects.Declarations.Parser.geometry form name block.checks
    return before ++ unguard block ++ (← partition fuel tail)
  | 0,_ => none

private def split? (text : String) : Option (List String) := do
  guard (text.contains '#')
  let lines := (Source.Rows.fields text).toList
  partition lines.length lines

/-- Keep every original byte. The supported preprocessing groups put the
    guarded typedef and each adjacent stretch of ordinary code in its own
    fragment. Other sections stay intact. -/
def fragments (text : String) :=
  match split? text with
  | none => [text]
  | some blocks => if joinLines blocks = text then blocks else [text]

theorem original (text : String) : String.intercalate "\n" (fragments text) = text := by
  cases p : split? text with
  | none => simp [fragments,p,String.intercalate,String.intercalate.go]
  | some blocks =>
    simp only [fragments,p,joinLines]
    split
    · assumption
    · rfl

end Vive.C.Resources
