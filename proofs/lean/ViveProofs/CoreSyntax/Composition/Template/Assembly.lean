-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.CoreSyntax.Composition.Dimensions
import ViveProofs.CoreSyntax.Composition.Templates
import ViveProofs.CoreSyntax.Composition.Template.Frame
import ViveProofs.Parser.Family.Assembly.Rebind

/-! An assembly declaration family binds the interpolation names.
    The body can start with either header and contain fragment calls.
    An explicit frame without calls derives the full Core production. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Parser.Family.Assembly (Symbolic)
open Parser.Family.Declared (Document Signature header_iff)
open Vive.Surface.Frame.DeclarationFamily (readLine)
open Vive.Surface.Frame.DeclarationFamily renaming header → familyHeader

/-- Retain all physical rows of a continued heading on a sibling split. -/
def Part.takeBody (p : Part) (k : Nat) : Part :=
  ⟨p.head,p.tail.take (p.continued+k)⟩

theorem Part.takeBody_covers (p : Part) (k : Nat) :
    (p.takeBody k).source ++ p.heading.tail.drop k = p.source := by
  simp [takeBody,heading,source,List.drop_drop]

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
      readLine (familyHeader false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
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
      readLine (familyHeader false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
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

private def blockRule (names : Array String) :=
  if names.isEmpty then "declaration-block" else "template-block"

private def selector? (path heading : String) (outer : Bool) : Option (String × Array String) := do
  match kindWords heading with
  | "namespace"::_ => return ("namespace-header",#[])
  | "family"::_ =>
    guard outer
    let (_,params) ← (readLine (accept "pub" *> familyHeader false) path heading 1).toOption
    return ("family-header", params.map (·.key))
  | "static"::"for"::_ => return ("static-header", ← Staged.loopNames? path heading)
  | _ => none

def resolved (names : Array String) (hd : String) : Bool :=
  !hd.contains '{' || !(words false (Frame.Substitution.text hd (formals names))).any (·.contains '{')

private def boundary (hd : String) (xs : List String) :=
  let asm := Vive.Source.AssemblyText.nativeHead hd.toSubstring.trimLeft
  Frame.FamilyBody.locate (layoutRows xs) (fun s => Frame.FamilyBody.content s && depth s ≤ depth hd) 0 (.start asm)

private def nested (hd : String) (rows : List String) := boundary hd rows = rows.length

private instance : Decidable (nested hd xs) := by unfold nested; infer_instance

private def alternative (hd : String) (rows : List String) (i : Nat) :=
  rows[i]?.any fun other => depth hd == depth other && words false other == ["static","else"]

private def continuation (path hd : String) (xs : List String) :=
  if (kindWords hd).take 2 != ["static","for"] then 0 else
    ((Frame.StaticBlock.header path (hd::xs).toArray 0).toOption.map (fun p => p.2 - 1)).getD 0

/-- An else belongs to the predicate and an end belongs to the leaf.
    Subsequent declarations resume in the enclosing scope. -/
private def region? (outer : Bool) (path hd : String) (rows : List String) : Option (Fin rows.length) := do
  guard (!outer)
  let count := continuation path hd rows
  let i := count + boundary hd (rows.drop count)
  let stop := if alternative hd rows i then i + 1 + boundary hd (rows.drop (i+1))
    else if rows[i]?.any (fun row => words true row == ["end"]) then i+1
    else i
  if h : rows[stop]?.isSome then some ⟨stop,by simpa using h⟩ else none

private def sibling (hd : String) (rows : List String) :=
  rows.head?.any (fun row => depth row == depth hd)

/-- A supplied word alone can spell either `fault` or `end`.
    The physical frame and its siblings determine the valid split. -/
private def closings (sg : Rules) (names : Array String) (rows : List String) :=
  rows.zipIdx.filterMap fun (row,i) =>
    if Template.Closes sg names (words false row) then some (i+1) else none

/-- After normalizing instruction blocks, a remaining selector governs
    assembly clauses. Read those scopes as for a staged fragment. The
    prepared declaration still derives concrete target and member rows. -/
private def Clauses (sg cg : Rules) (path : String) (names : Array String) (src : List String) :=
  let normalized := assemblyRows src true
  let rows := active true normalized.rows
  if rows.any (fun r => Frame.FamilyDirective.control r.toSubstring.trimLeft) then
    Staged.Payload sg cg path src normalized.rows names
  else
    normalized.Valid sg cg path names ∧
    SectionRows (fun s => Staged.TargetRow sg cg names s ∨ Sentence sg "fragment-call" path s .mixed)
      (fun s => Staged.Clause sg cg names s ∨ Sentence sg "fragment-call" path s .mixed) rows

private def clauses (c : Closed sg) (cg : Rules) (path : String) (names : Array String) (src : List String) :
    Decidable (Clauses sg cg path names src) := by
  unfold Clauses
  dsimp only
  let normalized := assemblyRows src true
  letI := normalized.valid c cg path names
  letI := Staged.payload c cg path src normalized.rows names
  letI : DecidablePred (fun s => Sentence sg "fragment-call" path s .mixed) := fun s => sentence c _ _ s _
  split <;> infer_instance

private def headWord (text : String) :=
  let key := text.takeWhile fun c => !c.isWhitespace
  (key,(text.drop key.length).trimLeft)

/-- Keep the written signature, including adjacent punctuation, while
    choosing a declaration kind permitted by its two keyword bindings. -/
private def headerParts (hd : String) :=
  let rows := (layoutRows (hd.splitOn "\n")).toList
  let raw := Part.mk (rows.headD "") rows.tail
  let (mode,tail) := headWord (raw.physical?.getD raw).text.trimLeft
  (mode,headWord tail)

def Selected (sg cg : Rules) (path : String) (names : Array String) (hd : String) (xs : List String) :=
  let h := headerParts hd
  Template.Spells sg names h.1 "asm" ∧ resolved names hd ∧ Symbolic names hd ∧
    ((∃ k ∈ ["fn","proc"], Template.Spells sg names h.2.1 k ∧
      Sentence sg "assembly-header" path ("asm " ++ k ++ " " ++ Template.form names h.2.2) .mixed) ∨
      Template.WithContract sg names (h.2.1 :: words false h.2.2) "proc" (fun ws => AssemblyHead cg ("asm"::ws))) ∧
    Ended true xs (Clauses sg cg path names) (Template.Closes sg names)

private def selected (c : Closed sg) (r : Ebnf.Reference md) (path names hd xs) :
    Decidable (Selected sg r.rules path names hd xs) := by
  let h := headerParts hd
  letI : DecidablePred (fun k : String => Template.Spells sg names h.2.1 k ∧
      Sentence sg "assembly-header" path ("asm " ++ k ++ " " ++ Template.form names h.2.2) .mixed) := fun k =>
    letI := sentence c "assembly-header" path ("asm " ++ k ++ " " ++ Template.form names h.2.2) .mixed
    inferInstance
  letI := Template.withContract sg names (h.2.1 :: words false h.2.2) "proc" _ (fun ws => assemblyHead r ("asm"::ws))
  letI := ended true xs (Clauses sg r.rules path names) (clauses c r.rules path names) (Template.Closes sg names)
  unfold Selected
  dsimp only
  infer_instance

/-- Each header introduces names only for its indented body. A
    predicate inside a family or loop checks both arms under the
    incoming names. A template may mix complete assembly declarations
    with procedures, methods, logical declarations and storage rows. -/
def Scoped (sg cg : Rules) (path : String) (outer : Bool) (names : Array String) : List String → Prop
  | [] => False
  | h::rest =>
    let raw : Part := ⟨h,rest⟩
    let p := raw.heading
    let hd := p.head
    let xs := p.tail
    match Staged.localName? path hd with
    | some name => outer = false ∧ Sentence sg "family-declaration" path hd.trimLeft (.logical (some names)) ∧
        sibling hd xs ∧ Scoped sg cg path false (names.push name) xs
    | none =>
      match region? outer path hd xs with
      | some stop =>
        (sibling hd (xs.drop stop.val) ∧
          Scoped sg cg path false names (raw.takeBody stop.val).source ∧
          Scoped sg cg path false names (xs.drop stop.val)) ∨
        (∃ k ∈ closings sg names xs,
          stop.val < k ∧ ((raw.takeBody k).WithDimensions sg path (Template.Frame sg cg path names) ∨
            Selected sg cg path names hd (xs.take k)) ∧
            (xs.drop k = [] ∨ sibling hd (xs.drop k) ∧ Scoped sg cg path false names (xs.drop k)))
      | none =>
        match selector? path hd outer with
        | some (rule,params) =>
          let count := continuation path hd xs
          (if count = 0 then Sentence sg rule path hd (.mixed (some names))
            else Template.Prefix sg path (hd::xs).toArray 0 (count+1)) ∧
            nested hd (xs.drop count) ∧ Scoped sg cg path false (names ++ params) (xs.drop count)
        | none =>
          match Staged.command hd hd with
          | .predicate value =>
            let i := boundary hd xs
            let after := xs.drop (i+1)
            outer = false ∧ Sentence sg "logical-value" path value (.mixed (some names)) ∧
              Scoped sg cg path false names (xs.take i) ∧
              (i = xs.length ∨ alternative hd xs i ∧ nested hd after ∧ Scoped sg cg path false names after)
          | _ =>
            if (kindWords hd).head? == some "asm" then
              (resolved names hd ∧ Symbolic names hd ∧ InstructionBlock sg cg path (Clauses sg cg path names) hd xs) ∨
                Selected sg cg path names hd xs
            else outer = false ∧
              (FrameBlock cg ((hd::xs).map (Template.form names)) ∨
                (∃ rule ∈ (Template.rule p).toList, Template.Stored sg cg names p rule) ∨
                (nested hd xs ∧ Sentence sg (blockRule names) path (printRows (hd::xs)) (.logical (some names))) ∨
                raw.WithDimensions sg path (Template.Frame sg cg path names) ∨ Selected sg cg path names hd xs)
termination_by lines => lines.length
decreasing_by
  all_goals simp_wf
  all_goals try
    have bound := stop.isLt
    simp [xs,p,raw,Part.heading] at bound
  all_goals simp only [Part.heading,Part.takeBody,Part.source,List.length_cons,List.length_take,List.length_drop] at *
  all_goals omega

private def decideScopes (c : Closed sg) (r : Ebnf.Reference md) (path : String) (outer : Bool) (names : Array String) :
    (n : Nat) → (lines : List String) → lines.length ≤ n → Decidable (Scoped sg r.rules path outer names lines)
  | _, [], _ => by unfold Scoped; infer_instance
  | 0, hd::xs, h => by simp at h
  | n+1, first::rest, h => by
    let raw : Part := ⟨first,rest⟩
    let p := raw.heading
    let hd := p.head
    let xs := p.tail
    have size : xs.length ≤ n := by simp [xs,p,raw,Part.heading]; simp at h; omega
    unfold Scoped
    dsimp only
    split
    · rename_i name _
      letI := sentence c "family-declaration" path hd.trimLeft (.logical (some names))
      letI := decideScopes c r path false (names.push name) n xs size
      infer_instance
    · split
      · rename_i stop _
        have fits : stop.val < xs.length := stop.isLt
        letI := decideScopes c r path false names n (raw.takeBody stop.val).source
          (by simp [xs,p,Part.heading,raw] at fits; simp [raw,Part.takeBody,Part.source]; simp at h; omega)
        letI := decideScopes c r path false names n (xs.drop stop.val) (by simp; omega)
        letI : DecidablePred (fun k : Nat =>
            stop.val < k ∧ ((raw.takeBody k).WithDimensions sg path (Template.Frame sg r.rules path names) ∨
              Selected sg r.rules path names hd (xs.take k)) ∧
              (xs.drop k = [] ∨ sibling hd (xs.drop k) ∧ Scoped sg r.rules path false names (xs.drop k))) :=
          fun k => by
            letI := selected c r path names hd (xs.take k)
            letI := (raw.takeBody k).withDimensions c path _ (Template.frame c r path names)
            letI := decideScopes c r path false names n (xs.drop k) (by simp; omega)
            infer_instance
        infer_instance
      · split
        · rename_i rule params _
          letI := sentence c rule path hd (.mixed (some names))
          letI := decideScopes c r path false (names ++ params) n (xs.drop (continuation path hd xs)) (by simp; omega)
          split <;> infer_instance
        · split
          · rename_i value _
            letI := sentence c "logical-value" path value (.mixed (some names))
            letI := decideScopes c r path false names n (xs.take (boundary hd xs)) (by simp; omega)
            letI := decideScopes c r path false names n (xs.drop (boundary hd xs+1)) (by simp; omega)
            infer_instance
          · letI : DecidablePred (Clauses sg r.rules path names) := clauses c r.rules path names
            letI := instructionBlock c r path (Clauses sg r.rules path names) hd xs
            letI := sentence c (blockRule names) path (printRows (hd::xs)) (.logical (some names))
            letI := raw.withDimensions c path _ (Template.frame c r path names)
            letI := selected c r path names hd xs
            split <;> infer_instance

def scoped_ (c : Closed sg) (r : Ebnf.Reference md) (path : String) (outer : Bool) (names : Array String)
    (lines : List String) : Decidable (Scoped sg r.rules path outer names lines) :=
  decideScopes c r path outer names _ lines (Nat.le_refl _)

end NamedAssembly

end ViveProofs.CoreSyntax.Composition
