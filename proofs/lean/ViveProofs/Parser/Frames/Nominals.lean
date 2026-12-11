-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Procedure
import ViveProofs.Parser.Frames.Prefix
import ViveProofs.Parser.Headers.Parameters
import ViveProofs.Parser.Frames.Settings
import ViveProofs.Parser.Frames.Directives

/-! Nominal declarations produce one located Core line. Record
    permissions and fields remain in order, with commas delimiting
    variant arms and unnamed payloads numbered within their own arm. -/
namespace ViveProofs.Parser.Frames.Nominals
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame hiding Declaration
open Vive.Source (Declaration)
open Operands (Operand operand_iff TypeOperand typeOperand_iff)
open Declarations (Series manyWhile_iff)

def PayloadGroup (s : Cursor) (fields : List String) (t : Cursor) :=
  ∃ names u, TokenPrefix Nominal.adjacentNames s names u ∧
    ∃ word, TypeOperand [",",")"] u word t ∧ (names = [] ∨ word.contains ':') ∧
      Vive.Source.sharedTypes (names.map (·.text) ++ [word]) = fields

theorem payloadGroup_iff : Reads Nominal.payloadGroup s fields t ↔ PayloadGroup s fields t := by
  unfold PayloadGroup
  simp [Nominal.payloadGroup,reads_ite,takePrefix_iff,typeOperand_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨names,_,leading,word,_,read,typed,eq,rfl⟩
    exact ⟨names.toList,_,leading,word,read,by simpa using typed,eq⟩
  · rintro ⟨names,_,leading,word,read,typed,eq⟩
    exact ⟨names.toArray,_,leading,word,_,read,by simpa using typed,eq,rfl⟩

def Payloads (s : Cursor) (args : List String) (t : Cursor) :=
  if (token s).text = "(" then
    ∃ groups, Parens PayloadGroup s groups t ∧ groups.flatten = args
  else args = [] ∧ t = s

theorem payloads_iff : Reads Nominal.payloads s args t ↔ Payloads s args t := by
  by_cases has : (token s).text = "("
  · simp [Nominal.payloads,Payloads,reads_ite,parens_iff,and_assoc,exists_and_left,has]
    constructor
    · rintro ⟨xs,read,rfl⟩
      exact ⟨xs.toList,read.map (fun _ _ _ => payloadGroup_iff.mp),rfl⟩
    · rintro ⟨xs,read,rfl⟩
      exact ⟨xs.toArray,read.map (fun _ _ _ => payloadGroup_iff.mpr),rfl⟩
  · simp [Nominal.payloads,Payloads,reads_ite,and_assoc,exists_and_left,has]
    exact fun _ => eq_comm

theorem Payloads.span (h : Payloads s args t) : Span s t := by
  unfold Payloads at h
  split at h
  · obtain ⟨_,read,_⟩ := h
    apply read.span
    rintro _ _ _ ⟨_,_,leading,_,word,_⟩
    exact leading.span.trans word.span
  · rw [h.2]; exact .refl

def EndArm (s t : Cursor) :=
  ((token s).text = "," ∧ advance s = t) ∨ ((token s).text = "}" ∧ s = t)

def Arm (s : Cursor) (words : List String) (t : Cursor) :=
  ∃ args u, Payloads (advance s) args u ∧ EndArm u t ∧ words = (token s).text :: Nominal.fields args

theorem fields_at (xs : List String) (i : Nat) :
    (Nominal.fields xs)[i]? = xs[i]?.map (fun x => if x.contains ':' then x else s!"field{i}:{x}") := by
  simp [Nominal.fields,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,Function.comp_def]

theorem arm_iff : Reads Nominal.arm s words t ↔ Arm s words t := by
  simp [Nominal.arm,payloads_iff,accept_bind,reads_ite,and_assoc,exists_and_left]
  unfold Arm EndArm
  refine exists_congr fun args => exists_congr fun u => and_congr_right fun _ => ?_
  by_cases comma : (token u).text = ","
  · simp [comma,eq_comm,and_comm]
  by_cases last : (token u).text = "}" <;> simp [comma,last,eq_comm,and_comm]

theorem Arm.span (h : Arm s words t) : Span s t := by
  obtain ⟨_,_,payload,finish,_⟩ := h
  rcases finish with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact (Span.advance.trans payload.span).trans .advance
  · exact Span.advance.trans payload.span

def fieldPrefix (now next : Token) :=
  (Vive.Source.RecordMembers.isMarker now.text && next.text != ":" && next.text != "(") ||
  (Vive.Identifier.valid now.text true && Vive.Identifier.valid next.text true)

def PrefixChoice (s : Cursor) (names : List String) (t : Cursor) :=
  if (token s 1).text = "(" then
    ∃ target : String × List String, Headers.Target s target t ∧ target.1 :: "(" :: target.2 ++ [")"] = names
  else [] = names ∧ s = t

theorem selectedPrefix_iff : Reads Nominal.selectedPrefix s names t ↔ PrefixChoice s names t := by
  by_cases h : (token s 1).text = "(" <;>
    simp [Nominal.selectedPrefix,PrefixChoice,reads_ite,Headers.target_iff,and_assoc,exists_and_left,h]

theorem PrefixChoice.span (h : PrefixChoice s names t) : Span s t := by
  unfold PrefixChoice at h
  split at h
  · obtain ⟨_,target,_⟩ := h
    exact target.span
  · rw [h.2]; exact .refl

private theorem selectedMember (symbols : Vive.Surface.ValueNames) (base : Vive.Surface.Expr) (key : Token) :
    selectedField symbols base key =
      .field (match symbols.selected?.bind (· base (.field key.text)) with
        | some (.child child) => .field base (key.toSite.token child)
        | some .payload => .index base key.toSite (.literalAt key.toSite 0)
        | none => base) key := rfl

/-- A visible selector inserts its physical child before the authored field. -/
theorem childPath (symbols : Vive.Surface.ValueNames) (base : Vive.Surface.Expr) (key : Token)
    (hit : symbols.selected?.bind (· base (.field key.text)) = some (.child child)) :
    selectedField symbols base key = .field (.field base (key.toSite.token child)) key := by
  rw [selectedMember,hit]

/-- A cell member selects the resident at zero before its visible field. -/
theorem payloadPath (symbols : Vive.Surface.ValueNames) (base : Vive.Surface.Expr) (key : Token)
    (hit : symbols.selected?.bind (· base (.field key.text)) = some .payload) :
    selectedField symbols base key = .field (.index base key.toSite (.literalAt key.toSite 0)) key := by
  rw [selectedMember,hit]

theorem directPath (symbols : Vive.Surface.ValueNames) (base : Vive.Surface.Expr) (key : Token)
    (absent : symbols.selected?.bind (· base (.field key.text)) = none) :
    selectedField symbols base key = .field base key := by
  rw [selectedMember,absent]


def Member (s : Cursor) (words : List String) (t : Cursor) :=
  ∃ flags u, TokenPrefix fieldPrefix s flags u ∧ ∃ selectors q, PrefixChoice u selectors q ∧
    ∃ field v, TypeOperand [";","}"] q field v ∧ field.contains ':' ∧
    (Vive.Source.RecordMembers.expand [] [] (Vive.Source.RecordMembers.selections (flags.map (·.text) ++ selectors ++ [field])).1).isSome ∧
    (token v).text = ";" ∧ advance v = t ∧ flags.map (·.text) ++ selectors ++ [field] = words

theorem member_iff : Reads Nominal.member s words t ↔ Member s words t := by
  unfold Member fieldPrefix
  simp [Nominal.member,reads_ite,takePrefix_iff,selectedPrefix_iff,typeOperand_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨fs,_,flags,rest⟩
    exact ⟨fs.toList,_,flags,rest⟩
  · rintro ⟨fs,_,flags,rest⟩
    exact ⟨fs.toArray,_,flags,rest⟩

theorem Member.span (h : Member s words t) : Span s t := by
  obtain ⟨_,_,flags,_,_,selected,_,_,field,_,_,_,rfl,_⟩ := h
  exact ((flags.span.trans selected.span).trans field.span).trans .advance

def Item (kind : String) := if kind = "variant" then Arm else Member

private theorem item_iff : Reads (if kind = "variant" then Nominal.arm else Nominal.member) s xs t ↔ Item kind s xs t := by
  unfold Item
  split <;> simp_all [arm_iff,member_iff]

theorem Item.span (h : Item kind s words t) : Span s t := by
  unfold Item at h
  split at h <;> exact h.span

def Members (kind : String) (s : Cursor) (words : List String) (t : Cursor) :=
  (token s).text = "{" ∧ ∃ groups u, Series (fun v => (token v).text ≠ "}") (Item kind) (advance s) groups u ∧
    (token u).text = "}" ∧ advance u = t ∧ Nominal.dataWords kind groups = words

theorem members_iff : Reads (Nominal.members kind) s words t ↔ Members kind s words t := by
  simp [Nominal.members,manyWhile_iff item_iff,and_assoc,exists_and_left,Members]
  intro _
  constructor
  · rintro ⟨gs,_,items,rest⟩
    exact ⟨gs.toList,_,items,rest⟩
  · rintro ⟨gs,_,items,rest⟩
    exact ⟨gs.toArray,_,items,rest⟩

theorem Members.span (h : Members kind s words t) : Span s t := by
  obtain ⟨_,_,_,items,_,rfl,_⟩ := h
  exact (Span.advance.trans (items.span (fun m => m.span))).trans .advance

def Alias (name : String) (s : Cursor) (words : List String) (t : Cursor) :=
  (token s).text = "=" ∧ ∃ ty u, TypeOperand [";"] (advance s) ty u ∧ (token u).text = ";" ∧
    advance u = t ∧ ["type",name,"=",ty] = words

theorem alias_iff : Reads (Nominal.alias name) s words t ↔ Alias name s words t := by
  simp [Nominal.alias,typeOperand_iff,Alias,and_assoc,exists_and_left]

theorem Alias.span (h : Alias name s words t) : Span s t := by
  obtain ⟨_,_,_,ty,_,rfl,_⟩ := h
  exact (Span.advance.trans ty.span).trans .advance

def Definition (kind name : String) (mods : List String) (s : Cursor) (words : List String) (t : Cursor) :=
  if kind = "type" then Alias name s words t
  else if kind = "packed" then ∃ fields, Members kind s fields t ∧ "type" :: name :: "packed" :: fields = words
  else if kind = "struct" then
    ∃ alignment u, Setting "align" s alignment u ∧ ∃ fields, Members kind u fields t ∧
      mods ++ ["record",name,"repr","C"] ++ alignment ++ fields ++ ["derive","copy","forget"] = words
  else
    ∃ layout u, Settings kind name mods s layout u ∧ ∃ ds v, Derives u ds v ∧
      ∃ fields, Members kind v fields t ∧ layout ++ fields ++ ds = words

theorem definition_iff : Reads (Nominal.definition kind name mods) s words t ↔ Definition kind name mods s words t := by
  unfold Definition
  split
  · simp_all [Nominal.definition,alias_iff]
  split
  · simp_all [Nominal.definition,Nominal.packedWords,members_iff]
  split <;> simp_all [Nominal.definition,Nominal.structWords,setting_iff,settings_iff,derives_iff,members_iff]

theorem Definition.span (h : Definition kind name mods s words t) : Span s t := by
  unfold Definition at h
  split at h
  · exact h.span
  split at h
  · obtain ⟨_,body,_⟩ := h
    exact body.span
  split at h
  · obtain ⟨_,_,alignment,_,fields,_⟩ := h
    exact alignment.span.trans fields.span
  · obtain ⟨_,_,layout,_,_,ds,_,fields,_⟩ := h
    exact (layout.span.trans ds.span).trans fields.span

def Decl (file : Option String) (mods : List String) (s : Cursor) (d : Declaration) (t : Cursor) :=
  ∃ name u, Operand ["{","=","anchored","paired","align","repr","allocator","dispose","derive"] (advance s) name u ∧
    ∃ words, Definition (token s).text name mods u words t ∧
      ∃ raw, Nominal.declaration (Directives.line file s []) words = .ok raw ∧
        (Dimension.constants (t.tokens.extract s.pos t.pos)).declaration raw = d

theorem decl_iff : Reads (Nominal.parse file mods) s d t ↔ Decl file mods s d t := by
  simp [Nominal.parse,lift_iff,operand_iff,definition_iff,Decl,Nominal.nameStops,Data.declarationLine,Directives.line,and_assoc]
  constructor
  · rintro ⟨n,u,head,ws,_,body,v,read,rfl,result⟩
    exact ⟨n,u,head,ws,body,v,read,result⟩
  · rintro ⟨n,u,head,ws,body,v,read,result⟩
    exact ⟨n,u,head,ws,t,body,v,read,rfl,result⟩

theorem Decl.span (h : Decl file mods s d t) : Span s t := by
  obtain ⟨_,_,nom,_,body,_⟩ := h
  exact (Span.advance.trans nom.span).trans body.span

end ViveProofs.Parser.Frames.Nominals
