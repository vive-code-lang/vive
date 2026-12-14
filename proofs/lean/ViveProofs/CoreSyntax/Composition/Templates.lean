-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Origin
import ViveProofs.CoreSyntax.Composition.Template.Frame
import ViveProofs.CoreSyntax.Composition.Assembly
import Vive.Source.AssemblyText
import ViveProofs.Parser.Family.Assembly.Rebind

/-! The fragment and static headers use the Surface grammar. Their
    indented payloads contain assembly members and physical frame
    fields, tables or maps together with logical declarations. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Ebnf (Accepts)
open Vive.Surface.Frame.Collection (bodyMarker)

def depth (s : String) := Vive.Source.AssemblyText.width s.toSubstring

def FrameBlock (cg : Rules) (lines : List String) (scope? : Option (Rules × Array String) := none) : Prop :=
  let read := scope?.elim (fun _ : Bool => words false) (fun scope => Template.frameWords scope.1 scope.2)
  match lines with
  | [] => False
  | hd::xs =>
    let ws := read true hd
    let visible := ws.head? == some "pub"
    match if visible then ws.tail else ws with
    | "frame"::n::fs =>
      let clauses := active false xs
      (∀ line ∈ clauses, depth hd < depth line) ∧
        Accepts cg (.ref "frame") ((if visible then ["pub"] else []) ++ Ebnf.FrameRules.text n fs (clauses.map (read false)))
    | _ => False

instance : Decidable (FrameBlock cg xs scope?) := by
  unfold FrameBlock
  dsimp only
  split
  · infer_instance
  · split <;> infer_instance

def Static (sg cg : Rules) (path hd : String) (xs : List String) :=
  (Sentence sg "static-header" path hd .mixed ∧ Indented (active false xs) ∧ FrameBlock cg (active false xs)) ∨
    Template.Static sg cg path hd xs

def static_ (c : Closed sg) (cg : Rules) (path hd xs) : Decidable (Static sg cg path hd xs) :=
  letI := sentence c "static-header" path hd .mixed
  letI := Template.static_ c cg path hd xs
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ _))

namespace Staged

/-- An instruction block contributes physical members while its header
    opens the indentation level occupied by those members. The original
    text supplies the spelling of selectors and the depth of each row. -/
inductive Command
  | instructions (clause : String)
  | loop (source : String)
  | predicate (value : String)
  | alternative
  | local_ (source : String)
  | call (source : String)
  | member (source : String)

def command (raw physical : String) : Command :=
  let directive := Vive.Surface.Frame.FamilyDirective.control? raw.toSubstring.trimLeft
  let text := if directive.isSome || Vive.Surface.Frame.FamilyDirective.invokes raw.toSubstring
              then raw.trimLeft else physical.trimLeft
  if Vive.Source.AssemblyText.header raw.toSubstring then .instructions text
  else match words true text with
    | "static"::"for"::_ => .loop text
    | "static"::"if"::_ => .predicate (((text.drop "static".length).trimLeft.drop "if".length).trimLeft)
    | ["static","else"] => .alternative
    | "static"::"let"::_ => .local_ text
    | "expand"::_ => .call text
    | _ => if directive == some "let" || bodyMarker text then .local_ text else .member text

open Vive.Surface
open Parser.Family.Assembly (formals Symbolic)

def loopNames? (path line : String) : Option (Array String) := do
  let tokens ← (lex path line 1).toOption
  let (b,_) ← (Pass.finish (Frame.Family.binders true <* expect "in") {path,tokens,pos := 2}).toOption
  return b.names.filter (· != "_")

def localName? (path line : String) : Option String := do
  guard ((words false line).head? == some "static")
  let tokens ← (lex path line 1).toOption
  guard (Frame.FamilyDirective.operation tokens 0 == "let")
  let (key,_) ← (Frame.StaticWord.binder path tokens 0).toOption
  return key

/-- A formal can supply a range endpoint. Concrete ranges still derive
    through the Core vocabulary, including their ordering requirement. -/
private def range (names : Array String) (s : String) : Bool := Id.run do
  let [bank,tail] := s.splitOn "[" | return false
  let [a,b] := (tail.dropRight 1).splitOn ".." | return false
  let bound (x : String) := names.any (fun n => Frame.Family.unbraced n == x)
  return Vive.Identifier.valid (Vive.Core.Assembly.registerBase bank) && tail.endsWith "]" && (bound a || bound b) &&
    (bound a || a.toNat?.isSome) && (bound b || b.toNat?.isSome)

/-- A formal may select part of a feature probe. Keep the fixed digits
    and name pieces in place and check a possible spelling with the
    same feature reader used for concrete targets. -/
private def probe (sg : Rules) (names : Array String) (kind raw : String) : Bool :=
  let form := Template.form names
  match kind with
  | "X86-FEATURE" => match raw.splitOn "." with
    | [name,leaf,reg,bit] =>
      let digits := Std.HashMap.ofList (names.toList.map fun n => (n,"0"))
      let num (s : String) := Frame.Substitution.text s digits
      ["eax","ebx","ecx","edx"].any fun r =>
        decide (Template.Spells sg names reg r) &&
          Ebnf.vocabulary.token kind (String.intercalate "." [form name,num leaf,r,num bit])
    | _ => false
  | "ARM-FEATURE" => match raw.splitOn "." with
    | [name,flag,ext] =>
      ["HWCAP_","HWCAP2_"].any fun prefix_ =>
        let gate := prefix_ ++ form flag
        decide (Template.Spells sg names flag gate) &&
          Ebnf.vocabulary.token kind (String.intercalate "." [form name,gate,form ext])
    | _ => false
  | _ => false

/-- Derive the authored keywords directly. Read names and range
    endpoints with their formal bindings. Keep pipe text literal. -/
def vocabulary (sg : Rules) (names : Array String) : Grammar.Vocabulary String :=
  let form := Template.form names
  { literal := fun key raw => decide (Template.Spells sg names raw key)
    token := fun kind raw =>
      let word := if kind == "ASM-TEXT" then raw else form raw
      Ebnf.vocabulary.token kind word || kind == "ASM-CLOBBER" && range names word || probe sg names kind raw }

def TargetRow (sg cg : Rules) (names : Array String) (row : String) :=
  Grammar.Derives cg (vocabulary sg names) (.seq (.literal "target") (.ref "assembly-target")) (words true row)

instance : Decidable (TargetRow sg cg names row) := by unfold TargetRow; infer_instance

theorem TargetRow.original (h : TargetRow sg cg names row) :
    ∃ key args, words true row = key::args ∧ Template.Spells sg names key "target" ∧
      Grammar.Derives cg (vocabulary sg names) (.ref "assembly-target") args := by
  unfold TargetRow at h
  generalize words true row = xs at h ⊢
  cases h with
  | seq first args =>
    cases first with
    | literal hit => exact ⟨_,_,rfl,of_decide_eq_true hit,args⟩

def Clause (sg cg : Rules) (names : Array String) (row : String) :=
  Symbolic names row ∧
    (Grammar.Derives cg (vocabulary sg names) (.ref "assembly-member") (words true row) ∨ TargetRow sg cg names row)

instance : Decidable (Clause sg cg names row) := by unfold Clause; infer_instance

def Syntax (sg cg : Rules) (path : String) (names : Array String) : Command → Prop
  | .instructions s => s = "" ∨ ((words true s).head? = some "clobber" ∧ Member cg s)
  | .alternative => True
  | .loop s => Sentence sg "static-header" path s (.mixed (some names))
  | .predicate s => Sentence sg "logical-value" path s (.mixed (some names))
  | .local_ s => if bodyMarker s then Sentence sg "logical-line" path s .logical
                 else Sentence sg "static-binding" path s (.mixed (some names))
  | .call s => Sentence sg "fragment-call" path s .mixed
  | .member s => Clause sg cg names s

def syntax_ (c : Closed sg) (cg : Rules) (path : String) (names : Array String) (k : Command) : Decidable (Syntax sg cg path names k) := by
  cases k <;> unfold Syntax
  · infer_instance
  · exact sentence c _ _ _ _
  · exact sentence c _ _ _ _
  · infer_instance
  · dsimp only; split <;> exact sentence c _ _ _ _
  · exact sentence c _ _ _ _
  · infer_instance

open Vive.Source Vive.Surface.Frame Vive.Surface.Lexer in
/-- Dispatch by the first byte agrees with both complete directive readers. -/
theorem instruction_kind (row : Substring) :
    AssemblyText.kind row = if FamilyDirective.control row.trimLeft then .selector
      else if FamilyDirective.invokes row then .call else .instruction := by
  have absent (key : String) (nonempty : key.isEmpty = false)
      (different : RowHead.firstByte row.trimLeft ≠ byteAt key 0) :
      FamilyDirective.after row.trimLeft key = none := by
    simp [FamilyDirective.after,RowHead.dropPrefix?,nonempty,beq_iff_eq,different]
  have selector : (RowHead.firstByte row.trimLeft == ascii 's' && FamilyDirective.control row.trimLeft) =
      FamilyDirective.control row.trimLeft := by
    by_cases h : RowHead.firstByte row.trimLeft = ascii 's'
    · simp [h]
    · simp [FamilyDirective.control,FamilyDirective.control?,FamilyDirective.keyword?,absent "static" rfl h]
  have call : (RowHead.firstByte row.trimLeft == ascii 'e' && FamilyDirective.invokes row) =
      FamilyDirective.invokes row := by
    by_cases h : RowHead.firstByte row.trimLeft = ascii 'e'
    · simp [h]
    · simp [FamilyDirective.invokes,FamilyDirective.starts,absent "expand" rfl h]
  simp only [AssemblyText.kind,selector,call]

def directive (raw : String) := Vive.Source.AssemblyText.usesSource raw.toSubstring

structure Group where
  authored : String
  physical : String
  continued : Nat
  deriving Inhabited

/-- Read every operand in its directive's scope. Each continuation
    keeps its physical index but cannot open or close a block. -/
def groups : List String → List Group
  | [] => []
  | raw::xs =>
    let n := if directive raw then (Part.mk raw xs).continued else 0
    let extra := xs.take n
    ⟨printRows (raw::extra),raw,extra.length⟩ :: extra.map (fun _ => default) ++ groups (xs.drop n)
termination_by rows => rows.length

theorem groups_length (rows) : (groups rows).length = rows.length := by
  fun_induction groups rows
  · rw [groups]; rfl
  · rename_i raw xs n ih
    rw [groups]
    simp only [List.length_append,List.length_cons,List.length_map]
    change (xs.take n).length + 1 + (groups (xs.drop n)).length = xs.length + 1
    simp [ih]; omega

def commands (source normalized : List String) :=
  ((groups (layoutRows source).toList).zip normalized).filterMap fun (group,text) =>
    let raw := group.authored
    if (words true raw).isEmpty then none
    else some (raw.length - raw.trimLeft.length,command raw text)

def opens (k : Command) (depth : Nat) (tail : List (Nat × Command)) :=
  match k with
  | .instructions _ | .predicate _ | .alternative | .loop _ => true
  | .call _ => tail.head?.any (fun (x : Nat × Command) => decide (x.1 > depth))
  | _ => false

structure Scope where
  depth : Nat
  predicate : Bool
  names : Array String
  deriving Inhabited

/-- An outdent restores the enclosing scope and its pending predicate.
    Loop bindings enter only the indented body. Constants persist for
    subsequent siblings at their own depth. -/
def scopes (path : String) (stack : List Scope) (opening : Option (Array String)) :
    List (Nat × Command) → Option (List (Array String × Command))
  | [] => if opening.isSome then none else some []
  | (n,k)::rest => do
    -- An assembler macro can indent its literal members inside the
    -- current scope. This padding introduces no source binding.
    let literal := match k with
      | .member s => s.front == '|'
      | _ => false
    let n := if literal && opening.isNone then min n stack.head!.depth else n
    let other := k matches .alternative
    let (names,parents) ← match opening with
      | some names => do
        guard (n > stack.head!.depth && !other)
        pure (names,stack)
      | none => do
        let top::parents := stack.dropWhile (·.depth > n) | none
        guard (n != 0 && n == top.depth && (!other || top.predicate))
        pure (top.names,parents)
    let bound := match k with
      | .loop raw => names ++ (loopNames? path raw).getD #[]
      | .local_ raw => ((localName? path raw).map names.push).getD names
      | _ => names
    let inner := opens k n rest
    let here := {depth := n, predicate := k matches .predicate _, names := if inner then names else bound}
    return (names,k) :: (← scopes path (here::parents) (if inner then some bound else none) rest)

def Payload (sg cg : Rules) (path : String) (src lines : List String) (names : Array String := #[]) :=
  src.length = lines.length ∧
    match scopes path [⟨0,false,names⟩] (some names) (commands src lines) with
    | some parts => ∀ p ∈ parts, Syntax sg cg path p.1 p.2
    | none => False

def payload (c : Closed sg) (cg : Rules) (path src lines) (names : Array String := #[]) :
    Decidable (Payload sg cg path src lines names) := by
  letI : DecidablePred (fun p : Array String × Command => Syntax sg cg path p.1 p.2) :=
    fun p => syntax_ c cg path p.1 p.2
  unfold Payload
  split <;> infer_instance

end Staged

structure InstructionRows where
  rows : List String
  selections : List (List String × List String) := []

def InstructionRows.Valid (rows : InstructionRows) (sg cg : Rules) (path : String) (names : Array String := #[]) :=
  ∀ p ∈ rows.selections, Staged.Payload sg cg path p.1 p.2 names

def InstructionRows.valid (rows : InstructionRows) (c : Closed sg) (cg : Rules) (path : String) (names : Array String := #[]) :
    Decidable (rows.Valid sg cg path names) :=
  letI : DecidablePred (fun p : List String × List String => Staged.Payload sg cg path p.1 p.2 names) :=
    fun p => Staged.payload c cg path p.1 p.2 names
  inferInstanceAs (Decidable (∀ p ∈ rows.selections, Staged.Payload sg cg path p.1 p.2 names))

private def layoutRow (s : String) :=
  ["target","operand","clobber","instructions"].contains ((words true s).headD "")

/-- Use the block reader for the literal spelling of a physical member.
    An empty opener remains visible so the member grammar rejects it. -/
def assemblyRows (rows : List String) (supplied := false) : InstructionRows := Id.run do
  let call (s : String) := supplied && Vive.Surface.Frame.FamilyDirective.invokes s.toSubstring
  let opens (s : String) := Vive.Source.AssemblyText.header s.toSubstring || call s
  let src := layoutRows rows
  unless src.any opens do return {rows}
  let groups := (Staged.groups src.toList).toArray
  -- A final empty layout row can hold the closing parenthesis.
  let text := printRows (groups.toList.map (·.physical)) ++ "\n"
  let mut out := groups.map (·.authored)
  let mut selections := []
  for r in Vive.Source.Rows.all text do
    let head := out[r.number-1]!
    unless opens head do continue
    let .ok roles := Vive.Source.AssemblyText.prepare r.slice | continue
    let (stop,body) := Vive.Source.AssemblyText.read roles text (Vive.Source.AssemblyText.width r.slice) none r.after #[]
    if body.isEmpty then continue
    -- An indented body supplied to expand can inherit instructions
    -- from the fragment. Keep the call and check every nested selector.
    let inherited := call head
    let first := r.number + groups[r.number-1]!.continued
    let payload := src.extract first stop.number
    if inherited && payload.any layoutRow then continue
    let staged := payload.any Staged.directive
    unless inherited do
      let clause := if roles.clobbers.isEmpty then "" else
        (head.takeWhile Char.isWhitespace) ++ "clobber " ++ String.intercalate " " roles.clobbers.toList
      out := out.set! (r.number-1) clause
    for line in body do
      let raw := out[line.number-1]!
      -- An inner selector can bind marked operands. Check their concrete
      -- substitutions on the prepared stream after selection.
      if raw.trimLeft.front != '|' || (staged && raw.trimLeft.startsWith "|>") then
        let pad := raw.take (raw.length - raw.trimLeft.length)
        out := out.set! (line.number-1) (pad ++ "| " ++ line.words[1]!)
    if staged || inherited then
      selections := (payload.toList,(out.extract first stop.number).toList) :: selections
  return ⟨out.toList,selections⟩

/-- A fragment of literal instructions inherits the block and register
    roles of its caller. Only its original rows may use this reading.
    A fragment declaring its own assembly layout keeps that layout. -/
def fragmentRows (hd : String) (src normalized : List String) : List String :=
  if (kindWords hd).take 2 == ["asm","fragment"] && !src.any layoutRow then
    (assemblyRows ("instructions" :: src)).rows.tail
  else normalized

private def fragmentNames (path hd : String) : Array String :=
  let exported := (words false hd).head? == some "pub"
  let assembly := (kindWords hd).head? == some "asm"
  match Vive.Surface.Frame.DeclarationFamily.readLine
      (Vive.Surface.Frame.DeclarationFamily.reader true assembly exported) path hd 1 with
  | .ok (_,ps,_) => ps.filterMap fun p => if p.input.captured then none else some p.key
  | .error _ => #[]

/-- A staged fragment checks its supplied blocks in the same traversal
    that introduces their lexical names. -/
def Fragment (sg cg : Rules) (path hd : String) (src : List String) (normalized : InstructionRows) :=
  let xs := fragmentRows hd src normalized.rows
  Sentence sg "fragment-header" path hd .mixed ∧ (src.filter bodyMarker).length ≤ 1 ∧
    if (kindWords hd).head? == some "asm" then Staged.Payload sg cg path src xs (fragmentNames path hd)
    else (normalized.Valid sg cg path ∧ Indented (active true xs) ∧ active true xs ≠ [] ∧
      ∀ v ∈ active true xs, Item sg cg path v ∨ bodyMarker v) ∨
      Sentence sg "logical-declaration" path (printRows (hd::src)) (.logical (some (fragmentNames path hd)))

def fragment (c : Closed sg) (cg : Rules) (path hd src normalized) : Decidable (Fragment sg cg path hd src normalized) := by
  let xs := fragmentRows hd src normalized.rows
  letI := normalized.valid c cg path
  letI := sentence c "fragment-header" path hd .mixed
  letI : DecidablePred (Item sg cg path) := item c cg path
  letI := Staged.payload c cg path src xs (fragmentNames path hd)
  letI := sentence c "logical-declaration" path (printRows (hd::src)) (.logical (some (fragmentNames path hd)))
  unfold Fragment
  dsimp only
  split <;> infer_instance

end ViveProofs.CoreSyntax.Composition
