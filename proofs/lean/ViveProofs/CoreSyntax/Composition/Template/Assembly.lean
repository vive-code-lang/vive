-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.CoreSyntax.Composition.Templates
import ViveProofs.Parser.Family.Assembly.Rebind

/-! An assembly declaration family binds the interpolation names.
    The body can start with either header and contain fragment calls.
    An explicit frame without calls derives the full Core production. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Parser.Family.Assembly (Symbolic)
open Parser.Family.Declared (Document Signature header_iff)
open Vive.Surface.Frame.DeclarationFamily (header readLine)
namespace NamedAssembly

def Content (block : String → List String → Prop) : List String → Prop
  | [] => False
  | hd::xs => block hd xs

def content (check : ∀ hd xs, Decidable (block hd xs)) (xs) : Decidable (Content block xs) :=
  match xs with
  | [] => .isFalse id
  | hd::xs => check hd xs

def Bound (path hd : String) (lines : List String) :=
  ∃ pair, Document (Signature false false) path hd 1 pair ∧ ∀ raw ∈ lines, Symbolic (pair.2.map (·.key)) raw

instance : Decidable (Bound path hd lines) := by
  unfold Bound
  simp only [←header_iff]
  exact found _ _ (fun _ => inferInstance)

def Family (sg : Rules) (path : String) (block : String → List String → Prop) (hd : String) (xs : List String) :=
  let rows := active true xs
  Sentence sg "family-header" path hd .mixed ∧ Indented rows ∧ Content block rows ∧ Bound path hd rows

abbrev Source (sg cg : Rules) (path : String) := Family sg path (SourceAssembly sg cg path)

def family (c : Closed sg) (path : String) (check : ∀ hd xs, Decidable (block hd xs)) (hd xs) :
    Decidable (Family sg path block hd xs) :=
  letI := sentence c "family-header" path hd .mixed
  letI := content check (active true xs)
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Source.original (h : Source sg cg path hd xs) :
    Sentence sg "family-header" path hd .mixed ∧ ∃ pair head members,
      readLine (header false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
      (∀ raw ∈ head::members, Symbolic (pair.2.map (·.key)) raw) ∧ SourceAssembly sg cg path head members := by
  obtain ⟨start,_,body,params,read,known⟩ := h
  cases eq : active true xs with
  | nil => rw [eq] at body; contradiction
  | cons head rest =>
    rw [eq] at body known
    exact ⟨start,params,head,rest,header_iff.mpr read,rfl,known,body⟩

theorem Source.concrete (r : Ebnf.Reference md) (h : Source sg r.rules path hd xs)
    (silent : ∀ v ∈ xs, ¬Sentence sg "fragment-call" path v .mixed) :
    Sentence sg "family-header" path hd .mixed ∧ ∃ pair head members body last tokens,
      readLine (header false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
      (∀ raw ∈ head::members, Symbolic (pair.2.map (·.key)) raw) ∧ active true members = body ++ [last] ∧
      tokens.flatten = words false head ++ ["\n"] ++ Ebnf.Assembly.content (body.map (located path)) ++ words true last ++ ["\n"] ∧
      Ebnf.Grouped r.rules (.ref "storage-assembly") tokens := by
  obtain ⟨start,params,head,more,read,eq,known,src⟩ := h.original
  have no : ∀ v ∈ active true more, ¬Sentence sg "fragment-call" path v .mixed := by
    intro v m
    have listed : v ∈ active true xs := eq.symm ▸ List.mem_cons_of_mem head (List.mem_filter.mp m).1
    exact silent _ (List.mem_filter.mp listed).1
  obtain ⟨_,_,_,rows,words_,derives⟩ := Assembly.original r ((SourceAssembly.concrete_iff no).mp src)
  exact ⟨start,params,head,more,_,_,_,read,eq,known,rows,words_,derives⟩

open Parser.Family.Assembly (formals)
open Vive.Surface

private def selector? (path heading : String) (outer : Bool) : Option (String × Array String) := do
  match kindWords heading with
  | "family"::_ =>
    guard outer
    let (_,params) ← (readLine (accept "pub" *> header false) path heading 1).toOption
    return ("family-header", params.map (·.key))
  | "static"::"for"::_ =>
    let tokens ← (lex path heading 1).toOption
    let (b,_) ← (Pass.finish (Frame.Family.binders true <* expect "in") {path,tokens,pos := 2}).toOption
    return ("static-header", b.names.filter (· != "_"))
  | _ => none

/-- Render only the operand names. Ordinary pipe payloads stay literal. -/
private def operands (names : Array String) (rows : List String) : List String :=
  if names.isEmpty then rows else
  let env := formals names
  rows.map fun raw => match words true raw with
    | "target"::_ | "clobber"::_ | "operand"::_ => Frame.Substitution.text raw env
    | _ => raw

def resolved (names : Array String) (hd : String) : Bool :=
  !hd.contains '{' || !(words false (Frame.Substitution.text hd (formals names))).any (·.contains '{')

private def depth (s : String) := Vive.Source.AssemblyText.width s.toSubstring

private def nested (hd : String) (rows : List String) := ∀ s ∈ rows, depth hd < depth s

private instance : Decidable (nested hd xs) := by unfold nested; infer_instance

private def boundary (hd : String) (xs : List String) := xs.findIdx (fun s => depth s ≤ depth hd)

private def alternative (hd : String) (rows : List String) (i : Nat) :=
  rows[i]?.any fun other => depth hd == depth other && words false other == ["static","else"]

private def localName? (path heading : String) : Option String := do
  guard ((words false heading).head? == some "static")
  let tokens ← (lex path heading 1).toOption
  guard (Frame.FamilyDirective.operation tokens 0 == "let")
  let (key,_) ← (Frame.StaticWord.binder path tokens 0).toOption
  return key

/-- An else belongs to the predicate and an end belongs to the leaf.
    Subsequent declarations resume in the enclosing scope. -/
private def region? (outer : Bool) (hd : String) (rows : List String) : Option (Fin rows.length) := do
  guard (!outer)
  let i := boundary hd rows
  let stop := if alternative hd rows i then i + 1 + boundary hd (rows.drop (i+1))
    else if rows[i]?.any (fun row => words true row == ["end"]) then i+1
    else i
  if h : rows[stop]?.isSome then some ⟨stop,by simpa using h⟩ else none

private def sibling (hd : String) (rows : List String) :=
  rows.head?.any (fun row => depth row == depth hd)

/-- After normalizing instruction blocks, a remaining selector governs
    assembly clauses. Read those scopes as for a staged fragment. The
    prepared declaration still derives concrete target and member rows. -/
private def Clauses (sg cg : Rules) (path : String) (names : Array String) (src : List String) :=
  let normalized := assemblyRows src true
  let rows := active true normalized.rows
  normalized.Valid sg cg path ∧
    if rows.any (fun r => Frame.FamilyDirective.control r.toSubstring.trimLeft) then
      Staged.Payload sg cg path src (operands names normalized.rows)
    else SourceSections sg cg path (operands names rows) ∧ ∀ s ∈ rows, Symbolic names s

private def clauses (c : Closed sg) (cg : Rules) (path : String) (names : Array String) (src : List String) :
    Decidable (Clauses sg cg path names src) := by
  unfold Clauses
  dsimp only
  let normalized := assemblyRows src true
  letI := normalized.valid c cg path
  letI := Staged.payload c cg path src (operands names normalized.rows)
  letI : DecidablePred (Start sg cg path) := start c cg path
  letI : DecidablePred (Item sg cg path) := item c cg path
  split <;> infer_instance

/-- Each header introduces names only for its indented body. A
    predicate inside a family or loop checks both arms under the
    incoming names. Each leaf is a complete assembly declaration. -/
def Scoped (sg cg : Rules) (path : String) (outer : Bool) (names : Array String) : List String → Prop
  | [] => False
  | hd::xs =>
    match localName? path hd with
    | some name => outer = false ∧ Sentence sg "family-declaration" path hd.trimLeft .logical ∧
        sibling hd xs ∧ Scoped sg cg path false (names.push name) xs
    | none =>
      match region? outer hd xs with
      | some stop =>
        sibling hd (xs.drop stop.val) ∧
        Scoped sg cg path false names (hd :: xs.take stop.val) ∧ Scoped sg cg path false names (xs.drop stop.val)
      | none =>
        match selector? path hd outer with
        | some (rule,params) => Sentence sg rule path hd .mixed ∧ nested hd xs ∧
            Scoped sg cg path false (names ++ params) xs
        | none =>
          match Staged.command hd hd with
          | .predicate value =>
            let i := boundary hd xs
            let after := xs.drop (i+1)
            outer = false ∧ Sentence sg "logical-value" path value .mixed ∧
              Scoped sg cg path false names (xs.take i) ∧
              (i = xs.length ∨ alternative hd xs i ∧ nested hd after ∧ Scoped sg cg path false names after)
          | _ =>
            resolved names hd ∧ Symbolic names hd ∧ InstructionBlock sg cg path (Clauses sg cg path names) hd xs
termination_by lines => lines.length
decreasing_by all_goals simp_wf <;> omega

private def decideScopes (c : Closed sg) (r : Ebnf.Reference md) (path : String) (outer : Bool) (names : Array String) :
    (n : Nat) → (lines : List String) → lines.length ≤ n → Decidable (Scoped sg r.rules path outer names lines)
  | _, [], _ => by unfold Scoped; infer_instance
  | 0, hd::xs, h => by simp at h
  | n+1, hd::xs, h => by
    have size : xs.length ≤ n := by simpa using h
    unfold Scoped
    split
    · rename_i name _
      letI := sentence c "family-declaration" path hd.trimLeft .logical
      letI := decideScopes c r path false (names.push name) n xs size
      infer_instance
    · split
      · rename_i stop _
        letI := decideScopes c r path false names n (hd :: xs.take stop.val) (by simp; omega)
        letI := decideScopes c r path false names n (xs.drop stop.val) (by simp; omega)
        infer_instance
      · split
        · rename_i rule params _
          letI := sentence c rule path hd .mixed
          letI := decideScopes c r path false (names ++ params) n xs size
          infer_instance
        · split
          · rename_i value _
            letI := sentence c "logical-value" path value .mixed
            letI := decideScopes c r path false names n (xs.take (boundary hd xs)) (by simp; omega)
            letI := decideScopes c r path false names n (xs.drop (boundary hd xs+1)) (by simp; omega)
            infer_instance
          · letI : DecidablePred (Clauses sg r.rules path names) := clauses c r.rules path names
            letI := instructionBlock c r path (Clauses sg r.rules path names) hd xs
            infer_instance

def scoped_ (c : Closed sg) (r : Ebnf.Reference md) (path : String) (outer : Bool) (names : Array String)
    (lines : List String) : Decidable (Scoped sg r.rules path outer names lines) :=
  decideScopes c r path outer names _ lines (Nat.le_refl _)

end NamedAssembly

end ViveProofs.CoreSyntax.Composition
