-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Parameters
import ViveProofs.Wire.Decimal

/-! Parameter groups form a comma-delimited sequence. At a configured
    terminal the sequence may be empty, including after a final comma. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Parse peek accept)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter HeaderPart parameterGroup parameters inputMode inputNames parameterSequence afterReceiver symbol)
open scoped Vive.Surface.Pass.Recursion

abbrev Roots := Option (Std.HashSet String)

def markedGroup (part : HeaderPart) (s : Cursor) :=
  (part matches .inputs) = true ∧ (token s).text = "<inputs>"

inductive Stage where | group | separator

/-- A qualified group starts a fresh sequence. Its root occupies one name
    in the enclosing sequence, irrespective of how many fields it adds. -/
inductive Sequence (part : HeaderPart) :
    PlaceTypes → Stage → List String → Array Parameter → Roots → Cursor → List Parameter → Cursor → Prop
  | empty (done : (token s).text ∈ stop) :
      Sequence part defaults .group stop fields roots s fields.toList s
  | plain (more : (token s).text ∉ stop) (ordinary : ¬markedGroup part s)
      (group : Group stop part defaults s ps u) (claim : inputNames fields roots none ps = .ok names)
      (tail : Sequence part defaults .separator stop (fields ++ ps.toArray) names u xs t) :
      Sequence part defaults .group stop fields roots s xs t
  | named (more : (token s).text ∉ stop) (marked : markedGroup part s)
      (name : Symbol (advance s) root u) (left : (token u).text = "(")
      (members : Sequence part defaults .group [")"] #[] none (advance u) ps v)
      (right : (token v).text = ")")
      (claim : inputNames fields roots (some root) (ps.map (Parameter.qualified root)) = .ok names)
      (tail : Sequence part defaults .separator stop
        (fields ++ (ps.map (Parameter.qualified root)).toArray) names (advance v) xs t) :
      Sequence part defaults .group stop fields roots s xs t
  | next (comma : (token s).text = ",") (tail : Sequence part (afterReceiver defaults) .group stop fields roots (advance s) xs t) :
      Sequence part defaults .separator stop fields roots s xs t
  | last (end_ : (token s).text ≠ ",") :
      Sequence part defaults .separator stop fields roots s fields.toList s

def Groups (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) :=
  Sequence part defaults .group stop #[] none

private abbrev Read := List String → Array Parameter → Roots → Parse (List Parameter)

private def separator (read : Read) (stop : List String) (fields : Array Parameter) (roots : Roots) : Parse (List Parameter) := do
  if ← accept "," then read stop fields roots else pure fields.toList

private def append (read : Read) (stop : List String) (fields : Array Parameter) (roots : Roots)
    (root? : Option String) (ps : List Parameter) : Parse (List Parameter) := do
  let names ← match inputNames fields roots root? ps with
    | .error why => Vive.Surface.syntaxError (← peek) why
    | .ok names => pure names
  separator read stop (fields ++ ps.toArray) names

private theorem append_iff {read : Read} : Reads (append read stop fields roots root? ps) s xs t ↔
    ∃ names, inputNames fields roots root? ps = .ok names ∧
      Reads (separator read stop (fields ++ ps.toArray) names) s xs t := by
  unfold append
  cases h : inputNames fields roots root? ps <;> simp [h]

private def start (part : HeaderPart) (defaults : PlaceTypes) (read : PlaceTypes → Read) : Read := fun stop fields roots => do
  let t ← peek
  if stop.contains t.text then return fields.toList
  if (part matches .inputs) && t.text == "<inputs>" then
    discard Vive.Surface.take
    let root ← symbol
    Vive.Surface.expect "("
    let members ← read defaults [")"] #[] none
    Vive.Surface.expect ")"
    append (read (afterReceiver defaults)) stop fields roots (some root) (members.map (Parameter.qualified root))
  else
    append (read (afterReceiver defaults)) stop fields roots none (← parameterGroup stop part defaults)

private def read (part : HeaderPart) (defaults : PlaceTypes) : Read :=
  parameterSequence part defaults

private theorem unfold_read : read part defaults stop fields roots = start part defaults (read part) stop fields roots := by
  unfold read
  rw [Vive.Surface.Frame.Logical.parameterSequence.eq_def]
  rfl

private theorem sound (part : HeaderPart) :
    ∀ defaults stop fields roots, Sound (Sequence part defaults .group stop fields roots) (read part defaults stop fields roots) := by
  apply Vive.Surface.Frame.Logical.parameterSequence.fixpoint_induct part (fun f => ∀ defaults stop fields roots, Sound
    (Sequence part defaults .group stop fields roots) (f defaults stop fields roots))
    (Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
       Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => sound_admissible _)
  intro f ih defaults stop fields roots s xs t h
  change Reads (start part defaults f stop fields roots) s xs t at h
  have next {fs names u} (k : Reads (separator (f (afterReceiver defaults)) stop fs names) u xs t) :
      Sequence part defaults .separator stop fs names u xs t := by
    simp [separator,accept_bind,and_assoc,exists_and_left] at k
    rcases k with ⟨end_,rfl,rfl⟩ | ⟨comma,rest⟩
    · exact .last end_
    · exact .next comma (ih _ _ _ _ _ _ _ rest)
  simp [start,reads_ite,group_iff,symbol_iff,append_iff,and_assoc,exists_and_left] at h
  rcases h with ⟨done,rfl,rfl⟩ | ⟨more,⟨input,mark,_,_,name,left,_,_,inside,right,_,claim,tail⟩ | ⟨plain,_,_,group,_,claim,tail⟩⟩
  · exact .empty done
  · exact .named more ⟨input,mark⟩ name left (ih _ _ _ _ _ _ _ inside) right claim (next tail)
  · exact .plain more (fun h => plain h.1 h.2) group claim (next tail)

private def resume (part : HeaderPart) (defaults : PlaceTypes) : Stage → Read
  | .group => read part defaults
  | .separator => separator (read part (afterReceiver defaults))

private theorem Sequence.reads (h : Sequence part defaults stage stop fields roots s ps t) :
    Reads (resume part defaults stage stop fields roots) s ps t := by
  induction h with
  | empty done => rw [resume,unfold_read]; simp [start,done,and_assoc,exists_and_left]
  | plain more ordinary group claim tail ih =>
    rw [resume,unfold_read]
    simp [start,reads_ite,group_iff,symbol_iff,append_iff,more,and_assoc,exists_and_left]
    exact .inr ⟨fun h k => ordinary ⟨h,k⟩,_,_,group,_,claim,ih⟩
  | named more marked name left members right claim tail inside ih =>
    rw [resume,unfold_read]
    simp [start,reads_ite,group_iff,symbol_iff,append_iff,more,and_assoc,exists_and_left]
    exact .inl ⟨marked.1,marked.2,_,_,name,left,_,_,inside,right,_,claim,ih⟩
  | next comma _ ih => simpa [resume,separator,accept_bind,comma] using ih
  | last end_ => simp [resume,separator,accept_bind,end_]

theorem parameters_iff : Reads (parameters stop part defaults) s xs t ↔ Groups stop part defaults s xs t :=
  ⟨sound _ _ _ _ _ _ _ _, Sequence.reads⟩

private theorem Sequence.span (h : Sequence part defaults stage stop fields roots s ps t) : Span s t := by
  induction h with
  | empty | last => exact .refl
  | plain _ _ group _ _ ih => exact group.span.trans ih
  | named _ _ name _ _ _ _ _ inside ih =>
    exact (((Span.advance.trans name.span).trans .advance).trans inside).trans (Span.advance.trans ih)
  | next _ _ ih => exact Span.advance.trans ih

theorem Groups.span (h : Groups stop part defaults s ps t) : Span s t := Sequence.span h

def permitted : HeaderPart → String → Prop
  | .inputs,m => m ∈ ["","out","edit","take","val"]
  | _,m => m = ""

theorem mode.allowed (h : mode part s m t) :
    permitted part (inputMode part defaults m ty name) := by
  cases part with
  | places | roles | results | suffix => simp [permitted,inputMode,h.1]
  | inputs =>
    by_cases shared : m = "view"
    · simp [permitted,inputMode,shared]
    simp only [inputMode,beq_iff_eq,shared,↓reduceIte]
    split
    · simp [permitted]
    simp only [mode] at h
    split at h
    · simp [permitted,h.1]
    · rcases h with ⟨active,rfl,_⟩ | ⟨_,rfl,_⟩
      · have marker := active.2
        simp [permitted,shared] at marker ⊢
        exact Or.inr (Or.inr marker)
      · simp [permitted]

open Grammar.Lexical (Name Subsequent Initial)

private theorem qualifiedName (path : List String) (good : ∀ n ∈ path, Name n true) :
    Name (Parameter.slotName path) true := by
  have join (xs : List String) (s : String) : (xs.foldl (· ++ ·) s).toList = s.toList ++ xs.flatMap String.toList := by
    induction xs generalizing s <;> simp_all [List.append_assoc]
  have app (a b : String) : (a ++ b).toList = a.toList ++ b.toList := by simp
  unfold Name Parameter.slotName
  dsimp only
  rw [app,String.join,join]
  refine ⟨by unfold Initial; decide,List.forall_mem_append.mpr ⟨?_,?_⟩⟩
  · intro c h
    change c ∈ ['v','a','r','g'] at h
    simp at h
    rcases h with rfl | rfl | rfl | rfl <;> unfold Subsequent Initial <;> decide
  · intro c h
    obtain ⟨_,item,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨n,member,rfl⟩ := List.mem_map.mp item
    simp only [app,List.mem_append] at hit
    rcases hit with ((mark | digit) | mark) | field
    · exact .inl (.inr (.inr (List.mem_singleton.mp mark)))
    · have h := (Wire.Numeral.rendered n.length).digits _ digit
      exact .inr (.inl (by simpa only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] using h))
    · exact .inl (.inr (.inr (List.mem_singleton.mp mark)))
    · exact Classical.byContradiction fun bad => (good n member).excludes bad field

private theorem seriesNames (seq : Declarations.Series more r s ns t)
    (valid : ∀ {u n v}, r u n v → Name n true) : ∀ n ∈ ns, Name n true := by
  induction seq with
  | stop => simp
  | next _ field _ ih => exact List.forall_mem_cons.mpr ⟨valid field,ih⟩

theorem FieldName.valid (h : FieldName part s n t) : Name n true := by
  have member {k} (h : ExitName k s n t) : Name n true := by
    unfold ExitName at h
    split at h
    · obtain ⟨_,⟨root,fields⟩,same,_⟩ := h
      rw [same]
      exact qualifiedName _ (List.forall_mem_cons.mpr ⟨root.2.1,seriesNames fields (fun x => x.2.1)⟩)
    · exact h.2.1
  cases part <;> first | exact member h | exact h.2.1

theorem Names.valid (h : Names stop part s names t) : ∀ n ∈ names, Name n true := by
  cases h with | group x rest => exact List.forall_mem_cons.mpr ⟨x.valid,seriesNames rest FieldName.valid⟩

private def Valid (part : HeaderPart) (x : Parameter) :=
  (Name x.name true ∧ permitted part x.mode) ∧ ∀ n ∈ x.inputPath, Name n true

private theorem Typed.unqualified (h : Typed part defaults m ann ns ps) :
    ∀ x ∈ ps, x.inputPath = [] := by
  induction h <;> simp_all

private theorem Group.fields (h : Group stop part defaults s ps t) :
    ∀ x ∈ ps, Valid part x := by
  rcases h with ⟨⟨rfl,_⟩,fields,_,rfl,_⟩ | ⟨_,h⟩
  · intro x mem
    have valid := List.all_eq_true.mp fields.property x mem
    simpa [Parameter.validInput,Valid,permitted,Grammar.Lexical.name_iff] using valid
  rcases h with ⟨⟨rfl,_⟩,_,⟨_,_,name,_,_,rfl⟩,rfl⟩ | ⟨_,h⟩
  · exact List.forall_mem_singleton.mpr ⟨⟨name.2.1,by simp [permitted]⟩,by simp⟩
  obtain ⟨_,_,m,⟨_,group⟩ | ⟨_,group⟩⟩ := h
  · obtain ⟨_,⟨_,_,_,_,n,_,_,_,_,rfl⟩,rfl⟩ := group
    exact List.forall_mem_singleton.mpr ⟨⟨n.valid,m.allowed⟩,by simp⟩
  · obtain ⟨_,_,ns,_,_,xs,_,types,defaults⟩ := group
    have valid : ∀ x ∈ xs, Valid part x := by
      intro x mem
      refine ⟨⟨ns.valid _ (types.names ▸ List.mem_map.mpr ⟨x,mem,rfl⟩),?_⟩,by simp [types.unqualified x mem]⟩
      rw [(types.fields x mem).1]
      exact m.allowed
    rcases defaults with ⟨_,rfl,_⟩ | ⟨_,_,_,_,rfl⟩
    · exact valid
    · intro x mem
      obtain ⟨y,inGroup,rfl⟩ := List.mem_map.mp mem
      exact valid y inGroup

theorem Group.valid (h : Group stop part defaults s ps t) :
    ∀ x ∈ ps, Name x.name true ∧ permitted part x.mode := fun x m => (h.fields x m).1

private theorem qualifyGroup_valid {ps : List Parameter} (name : Name root true) (fields : ∀ p ∈ ps, Valid part p) :
    ∀ x ∈ ps.map (Parameter.qualified root), Valid part x := by
  intro x mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨base,mode⟩,path⟩ := fields p h
  have good : ∀ n ∈ (p.qualified root).inputPath, Name n true := by
    simp only [Parameter.qualified,List.forall_mem_cons]
    refine ⟨name,?_⟩
    split
    · exact List.forall_mem_singleton.mpr base
    · exact path
  exact ⟨⟨qualifiedName _ good,mode⟩,good⟩

private theorem Sequence.valid (h : Sequence part defaults stage stop fields roots s ps t)
    (prev : ∀ x ∈ fields.toList, Valid part x) : ∀ x ∈ ps, Valid part x := by
  induction h with
  | empty | last => exact prev
  | next _ _ ih => exact ih prev
  | plain _ _ group _ _ ih =>
    apply ih
    simpa using List.forall_mem_append.mpr ⟨prev,group.fields⟩
  | named _ _ name _ _ _ _ _ inside ih =>
    apply ih
    simpa using List.forall_mem_append.mpr ⟨prev,qualifyGroup_valid name.2.1 (inside (by simp))⟩

theorem Groups.valid (h : Groups stop part defaults s ps t) :
    ∀ x ∈ ps, Name x.name true ∧ permitted part x.mode :=
  fun x m => (Sequence.valid h (by simp) x m).1

end ViveProofs.Parser.Headers
