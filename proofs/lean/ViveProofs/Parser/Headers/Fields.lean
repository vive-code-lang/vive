-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters
import ViveProofs.Grammar.Identifier
import ViveProofs.Parser.Operands.Reader
import ViveProofs.Parser.Declarations.Collect

/-! A group shares one mode and optional type annotation. An explicit
    annotation overrides the named and ambient type defaults for each
    field. The physical name grammar permits an internal hyphen. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter HeaderPart PlaceTable inputMode inheritedOpening symbol parameterMode parameterNames fieldName namedSlot memberPath exitName typeWord annotation parameter openingFields)
open Operands (Operand operand_iff)
open Declarations (Series manyWhile_iff)
open Grammar.Lexical (Name name_iff)

def Symbol (s : Cursor) (n : String) (t : Cursor) :=
  ((token s).text ≠ "true" ∧ (token s).text ≠ "false" ∧ (token s).operandName.unquoted.text = n) ∧
    Name n true ∧ advance s = t

theorem symbol_iff : Reads symbol s n t ↔ Symbol s n t := by
  simp [symbol,Vive.Surface.Frame.Logical.placeToken,Vive.Surface.Frame.bindingName,Vive.Surface.booleanWord,
    reads_ite,Symbol,name_iff,and_assoc,exists_and_left]
  by_cases eq : (token s).operandName.unquoted.text = n <;> simp [eq]

theorem Symbol.span (h : Symbol s n t) : Span s t := by rw [←h.2.2]; exact .advance

def hasMode (s : Cursor) := (token s).text ∈ ["edit","take","val","view","read"] ∧ Name (token s 1).operandName.unquoted.text true

def mode (part : HeaderPart) (s : Cursor) (m : String) (t : Cursor) : Prop :=
  match part with
  | .places | .roles | .results _ | .suffix _ => m = "" ∧ t = s
  | .inputs =>
    (hasMode s ∧ ((token s).text ≠ "read" ∧ (token s).lexical) ∧ m = (token s).text ∧ t = advance s) ∨
      (¬hasMode s ∧ m = "" ∧ t = s)

theorem mode_iff : Reads (parameterMode part) s m t ↔ mode part s m t := by
  cases part with
  | places | roles | results | suffix => simp [parameterMode,mode,eq_comm]
  | inputs =>
    simp [parameterMode,Vive.Surface.Frame.Logical.parameterModifier,Vive.Surface.Frame.Logical.Direct.modifier,mode,reads_ite,
      Vive.Surface.Frame.symbolText,name_iff,hasMode,and_assoc,exists_and_left]
    simp only [eq_comm,and_comm,and_assoc,and_left_comm]

theorem mode.span (h : mode part s m t) : Span s t := by
  cases part with
  | places | roles | results | suffix => rw [h.2]; exact .refl
  | inputs =>
    rcases h with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact .advance
    · exact .refl

def slotRole (role : String) (readOnly : Bool) : Vive.Source.SlotMode :=
  if readOnly then .read
  else if role == "val" then .value else if role == "edit" then .edit else .place

def further (stop : List String) (s : Cursor) := (token s).text ∉ ":" :: "," :: stop

inductive MemberPath (s : Cursor) : List String → Cursor → Prop
  | path (root : Symbol s x u) (fields : Series (fun v => (token v).text = ".")
      (fun v => Symbol (advance v)) u xs t) : MemberPath s (x :: xs) t

theorem memberPath_iff : Reads memberPath s path t ↔ MemberPath s path t := by
  have field {u k v} : Reads (Vive.Surface.take *> symbol) u k v ↔ Symbol (advance u) k v := by
    change Reads (Vive.Surface.take >>= fun _ => symbol) u k v ↔ _
    simp [symbol_iff,and_assoc,exists_and_left]
  simp only [memberPath,reads_bind,symbol_iff,manyWhile_iff field,beq_iff_eq,reads_pure]
  constructor
  · rintro ⟨_,_,n,_,_,rest,rfl,rfl⟩
    exact .path n rest
  · rintro ⟨n,rest⟩
    rename_i tail
    exact ⟨_,_,n,tail.toArray,_,rest,rfl,rfl⟩

def MemberSlot (known : PlaceTable) (path : List String) (name : String) :=
  name = Parameter.slotName path ∧ ∃ p, known[name]? = some p ∧ p.inputPath = path

theorem memberSlot_iff : PlaceTable.member? known path = some name ↔ MemberSlot known path name := by
  unfold PlaceTable.member? MemberSlot
  by_cases same : name = Parameter.slotName path
  · subst name
    cases h : known[Parameter.slotName path]? <;> simp [h]
  · simp [same, Ne.symm same]

def ExitName (known : PlaceTable) (s : Cursor) (name : String) (t : Cursor) :=
  if (token s 1).text = "." then
    ∃ path, MemberPath s path t ∧ MemberSlot known path name
  else Symbol s name t

theorem exitName_iff : Reads (exitName known) s name t ↔ ExitName known s name t := by
  by_cases dot : (token s 1).text = "."
  · simp [exitName,ExitName,dot,memberPath_iff,←memberSlot_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨path,u,read,last⟩
      cases h : known.member? path with
      | none => simp [h] at last
      | some n =>
        simp [h] at last
        obtain ⟨rfl,rfl⟩ := last
        exact ⟨path,read,h⟩
    · rintro ⟨path,read,h⟩
      exact ⟨path,t,read,by simp [h]⟩
  · simp [exitName,ExitName,dot,symbol_iff,and_assoc,exists_and_left]

def FieldName : HeaderPart → Cursor → String → Cursor → Prop
  | .results known | .suffix known => ExitName known
  | _ => Symbol

theorem FieldName.span (h : FieldName part s n t) : Span s t := by
  have member {k} (h : ExitName k s n t) : Span s t := by
    unfold ExitName at h
    split at h
    · obtain ⟨_,⟨root,fields⟩,_⟩ := h
      exact root.span.trans (fields.span (fun x => Span.advance.trans x.span))
    · exact h.span
  cases part <;> first | exact Symbol.span h | exact member h

theorem fieldName_iff : Reads (fieldName part) s n t ↔ FieldName part s n t := by
  cases part <;> first | exact symbol_iff | exact exitName_iff

theorem inputName_bind {f : Unit → Vive.Surface.Parse α} :
    Reads (Vive.Surface.Frame.Logical.checkInputName part masked >>= f) s x t ↔
      (part = .inputs → ¬hasMode s) ∧ Reads (f ()) s x t := by
  have checked {u : Unit} {v} : Reads (Vive.Surface.Frame.Logical.checkInputName part masked) s u v ↔
      (part = .inputs → ¬hasMode s) ∧ s = v := by
    cases u
    cases part <;> simp [Vive.Surface.Frame.Logical.checkInputName,reads_ite,
      Vive.Surface.Frame.Logical.parameterModifier,Vive.Surface.Frame.Logical.Direct.modifier,
      Vive.Surface.Frame.symbolText,name_iff,hasMode,and_assoc,exists_and_left]
  simp [checked,and_assoc,exists_and_left]
  intro _
  exact ⟨fun ⟨(),h⟩ => h, fun h => ⟨(),h⟩⟩

def Slot (part : HeaderPart) (m : String) (s : Cursor) (entry : String × String) (t : Cursor) :=
  (part = .inputs → ¬hasMode s) ∧
  ∃ n u, FieldName part s n u ∧
    ((part = .inputs ∧ (token u).text = "?" ∧ (m.isEmpty ∧ (token u).lexical) ∧ (n,"out") = entry ∧ advance u = t) ∨
     (¬ (part = .inputs ∧ (token u).text = "?") ∧ (n,m) = entry ∧ u = t))

theorem namedSlot_iff : Reads (namedSlot part m) s x t ↔ Slot part m s x t := by
  unfold namedSlot Slot
  rw [inputName_bind]
  refine and_congr_right fun _ => ?_
  simp only [reads_bind,fieldName_iff]
  refine exists_congr fun n => exists_congr fun u => and_congr_right fun _ => ?_
  cases part <;> by_cases q : (token u).text = "?" <;>
    simp [q,reads_ite,and_assoc,exists_and_left]
  exact fun _ _ => and_comm

theorem Slot.span (h : Slot part m s x t) : Span s t := by
  rcases h with ⟨_,_,_,name,⟨_,_,_,_,rfl⟩ | ⟨_,_,rfl⟩⟩
  · exact name.span.trans .advance
  · exact name.span

inductive Entries (stop : List String) (field : Cursor → α → Cursor → Prop) (s : Cursor) : List α → Cursor → Prop
  | group (name : field s x u) (others : Series (further stop) field u xs t) :
      Entries stop field s (x :: xs) t

abbrev Names stop part := Entries stop (FieldName part)
abbrev Slots stop part mode := Entries stop (Slot part mode)

theorem namesWith_iff {read : Vive.Surface.Parse α} {r : Cursor → α → Cursor → Prop}
    (field : ∀ {s n t}, Reads read s n t ↔ r s n t) :
    Reads (Vive.Surface.Frame.Logical.parameterNamesWith stop read) s xs t ↔ Entries stop r s xs t := by
  have no (xs : List String) (x : String) : xs.contains x = false ↔ x ∉ xs := by simp
  simp only [Vive.Surface.Frame.Logical.parameterNamesWith,reads_bind,field,
    manyWhile_iff field,reads_pure,Bool.not_eq_true',no]
  constructor
  · rintro ⟨_,_,n,_,_,rest,rfl,rfl⟩
    exact .group n rest
  · rintro ⟨n,rest⟩
    rename_i tail
    exact ⟨_,_,n,tail.toArray,_,rest,rfl,rfl⟩

theorem names_iff : Reads (parameterNames stop part) s xs t ↔ Names stop part s xs t := by
  exact namesWith_iff fieldName_iff

theorem Names.span (h : Names stop part s xs t) : Span s t := by
  cases h with | group n others => exact n.span.trans (others.span (fun x => x.span))

theorem Slots.span (h : Slots stop part m s xs t) : Span s t := by
  cases h with | group n others => exact n.span.trans (others.span (fun x => x.span))

def TypeWord (stop : List String) (s : Cursor) (ty : String) (t : Cursor) (physical := false) :=
  let spelling := fun (parts : Array String) (w : Token) =>
    if w.text.front == '`' && parts.contains "@" then Vive.Surface.Frame.symbolText w else w.text
  ∃ raw, Operands.Collected stop spelling s raw t ∧ WholeWords t.tokens s.pos t.pos ∧
    if physical ∧ (raw = "vacant" ∨ raw = "`vacant`") then "vacant" = ty else ∃ bound,
      Vive.Surface.Frame.boundWord (Vive.Surface.Frame.Logical.annotationScope s).1 t.pos raw = .ok bound ∧
        Vive.Surface.Frame.TypeNames.instantiate (Vive.Surface.Frame.Logical.annotationScope s).2 s.typeParams (Vive.Surface.Frame.TypeNames.expandNotation bound) = ty

theorem typeWord_iff : Reads (typeWord stop physical) s ty t ↔ TypeWord stop s ty t physical := by
  simp [typeWord,TypeWord,Operands.checkedType_iff,Operands.collectWord_iff,Operands.summary,and_assoc,exists_and_left]
  apply exists_congr
  intro raw
  split <;> simp_all [and_assoc,exists_and_left]
  · simp [←and_assoc]
  · constructor
    · rintro ⟨_,ok,whole,word,value,rfl,eq⟩; exact ⟨ok,whole,word,value,eq⟩
    · rintro ⟨ok,whole,word,value,eq⟩; exact ⟨t,ok,whole,word,value,rfl,eq⟩

theorem TypeWord.span (h : TypeWord stop s ty t physical) : Span s t :=
  let ⟨_,read,_⟩ := h; read.span

inductive Annotation (stop : List String) (s : Cursor) : Option String → Cursor → (physical : Bool := false) → Prop
  | inferred (no : (token s).text ≠ ":") : Annotation stop s none s physical
  | given (op : (token s).text = ":" ∧ (token s).lexical) (read : TypeWord ("," :: stop) (advance s) ty t physical) : Annotation stop s (some ty) t physical

theorem annotation_iff : Reads (annotation stop physical) s ty t ↔ Annotation stop s ty t physical := by
  simp [annotation,accept_bind,typeWord_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,written,_,read,rfl⟩)
    · exact .inferred no
    · exact .given ⟨kw,written⟩ read
  · intro h
    cases h with
    | inferred no => exact .inl ⟨no,rfl,rfl⟩
    | given kw read => exact .inr ⟨kw.1,kw.2,_,read,rfl⟩

theorem Annotation.span (h : Annotation stop s ty t physical) : Span s t := by
  cases h with
  | inferred => exact .refl
  | given _ read => exact Span.advance.trans read.span

theorem bound_type (d : PlaceTypes) (ty : Option String) :
    d.bindType ty = ty.map (Vive.Surface.Frame.TypeNames.instantiate d.nominals d.parameters) := by
  unfold PlaceTypes.bindType
  split
  · cases ty <;> simp [Vive.Surface.Frame.TypeNames.instantiate, *]
  · rfl

theorem named_type (d : PlaceTypes) (name : String) :
    d.named? name = d.named[name]?.map (Vive.Surface.Frame.TypeNames.instantiate d.nominals d.parameters) := by
  rw [PlaceTypes.named?,bound_type]

def lookup (part : HeaderPart) (defaults : PlaceTypes) (supplied : Option String) (n : String) :=
  (supplied <|> part.declaredType? n) <|> (defaults.named[n]? <|> defaults.defaultType).map (Vive.Surface.Frame.TypeNames.instantiate defaults.nominals defaults.parameters)

abbrev typedParameter (part : HeaderPart) (defaults : PlaceTypes) (ann : Option String)
    (m n ty : String) : Parameter :=
  {name := n,ty,mode := inputMode part defaults m ann n,
   opening? := inheritedOpening part defaults m ann n}

inductive Typed (part : HeaderPart) (defaults : PlaceTypes) (supplied : Option String) :
    List (String × String) → List Parameter → Prop
  | nil : Typed part defaults supplied [] []
  | field (found : lookup part defaults supplied n = some ty) (rest : Typed part defaults supplied ns xs) :
      Typed part defaults supplied ((n,m) :: ns) (typedParameter part defaults supplied m n ty :: xs)

theorem parameter_iff : Reads (parameter part defaults m ann n) s p t ↔
    ∃ ty, lookup part defaults ann n = some ty ∧ p = typedParameter part defaults ann m n ty ∧ s = t := by
  unfold parameter typedParameter lookup Vive.Surface.Frame.PlaceTypes.lookup Vive.Surface.Frame.HeaderRoles.lookup
  rw [bound_type]
  dsimp only
  cases (ann <|> part.declaredType? n) <|> (defaults.named[n]? <|> defaults.defaultType).map (Vive.Surface.Frame.TypeNames.instantiate defaults.nominals defaults.parameters) <;> simp [eq_comm]

theorem typed_iff {ns : List (String × String)} :
    Reads (ns.mapM fun (n,m) => parameter part defaults m ann n) s ps t ↔ Typed part defaults ann ns ps ∧ s = t := by
  induction ns generalizing s ps with
  | nil => simp; intro _; exact ⟨fun e => by cases e; exact .nil, fun h => by cases h; rfl⟩
  | cons x xs ih =>
    obtain ⟨n,m⟩ := x
    simp [List.mapM_cons,parameter_iff,ih,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,_,⟨_,known,rfl,rfl⟩,_,tail,rfl,rfl⟩
      exact ⟨.field known tail,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h with | field known tail => exact ⟨_,_,⟨_,known,rfl,rfl⟩,_,tail,rfl,rfl⟩

theorem Typed.names (h : Typed part defaults ann ns ps) : ps.map Parameter.name = ns.map Prod.fst := by
  induction h <;> simp_all

theorem Typed.fields (h : Typed part defaults ann ns ps) (x : Parameter) (mem : x ∈ ps) :
    ∃ m, (x.name,m) ∈ ns ∧ x.mode = inputMode part defaults m ann x.name ∧ lookup part defaults ann x.name = some x.ty := by
  induction h with
  | nil => simp at mem
  | field ty _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,.head _,rfl,ty⟩
    · obtain ⟨m,member,field⟩ := ih rest
      exact ⟨m,.tail _ member,field⟩

def OpeningField (s : Cursor) (entry : String × Token) (t : Cursor) :=
  ∃ key, Symbol s key t ∧ (key, (token s).unquoted) = entry

theorem openingField_iff : Reads Vive.Surface.Frame.Logical.openingField s entry t ↔ OpeningField s entry t := by
  simp [Vive.Surface.Frame.Logical.openingField, OpeningField, symbol_iff, and_assoc, exists_and_left]

theorem OpeningField.span (h : OpeningField s entry t) : Span s t :=
  let ⟨_, name, _⟩ := h; name.span

def OpeningFields (s : Cursor) (fs : List (String × Token)) (t : Cursor) :=
  ((token s).text = ".." ∧ [] = fs ∧ advance s = t) ∨
  ((token s).text ≠ ".." ∧ Entries [")"] OpeningField s fs t)

theorem openingFields_iff : Reads openingFields s fs t ↔ OpeningFields s fs t := by
  simp [openingFields,OpeningFields,accept_bind,namesWith_iff openingField_iff,and_assoc,exists_and_left]
  simp only [or_comm,and_comm,and_left_comm]

theorem OpeningFields.span (h : OpeningFields s fs t) : Span s t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,ns⟩
  · exact Span.advance
  · cases ns with | group n others => exact n.span.trans (others.span (fun x => x.span))

end ViveProofs.Parser.Headers
