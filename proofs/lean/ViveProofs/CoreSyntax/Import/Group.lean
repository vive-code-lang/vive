-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Grammar
import ViveProofs.CoreSyntax.Import.Row
import ViveProofs.Grammar.Literals.Strings
import ViveProofs.Parser.Lists
import ViveProofs.Parser.Path

/-! A file import binds a qualifier and an ordered list of explicit
    selections. The token sites locate each provider independently. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport ImportKind)
open Vive.Surface (Token Cursor)
open ViveProofs.Parser
open Grammar.Lexical (TextLiteral)

def Alias (s : Cursor) (initial name : String) (t : Cursor) : Prop :=
  if (token s).text = "as" then
    (CatalogLabel (advance s) ∧ (token (advance s)).operandName.unquoted.text = name) ∧ advance (advance s) = t
  else initial = name ∧ s = t

def MemberName (s : Cursor) (name : String) :=
  (token s).operandName.unquoted.text = name ∧ CatalogLabel s

def Selection (s : Cursor) (key : String × String) (t : Cursor) :=
  let next := advance s
  MemberName s key.1 ∧
    (if (token next).text = "as" then MemberName (advance next) key.2 ∧ advance (advance next) = t
     else key.1 = key.2 ∧ next = t) ∧ ¬Vive.Core.primitiveConversion key.2

theorem selection_iff : Reads FileImport.selection s key t ↔ Selection s key t := by
  obtain ⟨name,local_⟩ := key
  by_cases alias : (token (advance s)).text = "as" <;>
    simp [FileImport.selection,memberName_iff,accept_bind,Selection,MemberName,
      alias,reads_ite,and_assoc,exists_and_left]
  · constructor <;> rintro ⟨_,_,_,_,_,_⟩ <;> subst_vars <;> simp_all
  · constructor <;> rintro ⟨_,_,_,_,_⟩ <;> subst_vars <;> simp_all

def ModuleName (s : Cursor) (name : String) (t : Cursor) :=
  Named s (token s).text ∧ ∃ xs, Fields (advance s) xs t ∧
    spelling (token s).unquoted.text (xs.map Token.unquoted) = name

open Vive.Surface in
theorem moduleName_iff : Reads FileImport.moduleName s name t ↔ ModuleName s name t := by
  let part : Parse Vive.Surface.Token := do return (← identifier).unquoted
  let add := fun (path : String) (field : Vive.Surface.Token) => path ++ "." ++ field.unquoted.text
  have fields (root : String) : dottedFields part root =
      Pass.Recursion.loop (fieldStep identifier add) root := by
    unfold part dottedFields fieldStep add
    simp only [bind_assoc,pure_bind,bind_pure]
    rfl
  change Reads (do dottedFields part (← part).text) s name t ↔ _
  simp only [reads_bind,fields]
  simp [fieldLoop_iff (fun _ _ _ => reads_identifier),part,add,ModuleName,spelling,
    List.foldl_map,and_assoc,exists_and_left]

def FilePath (s : Cursor) (path : String) (t : Cursor) :=
  TextLiteral (token s).text path ∧ (System.FilePath.mk path).isRelative ∧
  path.endsWith ".vive" ∧ advance s = t

theorem filePath_iff : Reads FileImport.filePath s path t ↔ FilePath s path t := by
  simp only [FileImport.filePath,reads_bind,reads_take,and_assoc,exists_and_left,exists_eq_left']
  unfold FilePath
  rw [←Grammar.Lexical.path_iff]
  cases Vive.Source.PathLiteral.quoted (token s).text with
  | error e => simp
  | ok name =>
    simp [reads_ite,and_assoc]
    constructor
    · rintro ⟨a,b,rfl,c⟩; exact ⟨rfl,a,b,c⟩
    · rintro ⟨rfl,a,b,c⟩; exact ⟨a,b,rfl,c⟩

def Members (s : Cursor) (names : Array (String × String)) (t : Cursor) : Prop :=
  if (token s).text = "(" then
    ∃ u, Separated Selection (advance s) names.toList u ∧ (token u).text = ")" ∧ advance u = t
  else names = #[] ∧ s = t

def Bind (s : Cursor) (dep d : FileImport) (t : Cursor) : Prop :=
  if dep.protocol?.isSome then ¬dep.public_ ∧ dep = d ∧ s = t else
  ∃ alias u names, Alias s dep.defaultAlias alias u ∧ Header.Name alias ∧
    Members u names t ∧ (dep.public_ → names ≠ #[]) ∧ {dep with alias := some alias, selected := names} = d

private theorem selections_eq : Reads FileImport.selection = Selection := by
  funext _ _ _
  exact propext selection_iff

theorem members_iff : Reads FileImport.members s names t ↔ Members s names t := by
  by_cases op : (token s).text = "(" <;>
    simp [FileImport.members,Members,op,accept_bind,commaList_iff,selections_eq,and_assoc,exists_and_left]
  simp [←and_assoc,exists_and_right]

theorem qualifier_reads : Reads (FileImport.qualifier head dep) s n t ↔
    Alias s dep.defaultAlias n t ∧ Header.Name n := by
  by_cases kw : (token s).text = "as"
  · simp [FileImport.qualifier,Alias,kw,accept_bind,memberName_iff,and_assoc,exists_and_left]
    intro ok
    constructor
    · rintro ⟨stop,rfl⟩; exact ⟨rfl,stop,ok.physical⟩
    · rintro ⟨name,stop,_⟩; exact ⟨stop,name⟩
  · rw [←qualifier_iff]
    simp [FileImport.qualifier,Alias,kw,accept_bind]
    by_cases eq : dep.defaultAlias = n
    · subst n; cases Vive.Source.qualifierError? dep.defaultAlias <;> simp
    · cases Vive.Source.qualifierError? dep.defaultAlias <;> simp [eq]

theorem binding_iff : Reads (FileImport.binding head dep) s d t ↔ Bind s dep d t := by
  unfold FileImport.binding Bind
  by_cases lib : dep.protocol?.isSome
  · simp [lib,reads_ite]
  simp [lib,reads_ite,qualifier_reads,members_iff,and_assoc,exists_and_left]
  simp [←and_assoc,exists_and_right]

def Provider (kind : ImportKind) (s : Cursor) (d : FileImport) (t : Cursor) :=
  let relative := (token s).text.startsWith "\""
  ∃ name u, (if relative then FilePath s name u else ModuleName s name u) ∧
    Bind u {name,kind,line := (token s).line,column := (token s).column,relative,alias := none} d t

theorem provider_iff : Reads (FileImport.item kind) s d t ↔ Provider kind s d t := by
  unfold FileImport.item Provider
  simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  split <;> simp_all [filePath_iff,moduleName_iff,binding_iff]

private theorem providers_eq : Reads (FileImport.item kind) = Provider kind := by
  funext _ _ _
  exact propext provider_iff

def Group (s : Cursor) (deps : Array FileImport) (t : Cursor) : Prop :=
  let public_ := (token s).text == "pub"
  let start := if public_ then advance s else s
  (token start).text = "import" ∧ ∃ stop,
    Separated (Provider (if public_ then .publish else .plain)) (advance start) deps.toList stop ∧
      (token stop).text = "<eof>" ∧ advance stop = t

theorem declaration_iff : Reads FileImport.declaration s deps t ↔ Group s deps t := by
  by_cases pub : (token s).text = "pub" <;>
    simp [FileImport.declaration,Group,pub,accept_bind,commaList_iff,providers_eq,and_assoc,exists_and_left] <;>
    simp [←and_assoc,exists_and_right]

def Module (s : Cursor) (name : String) (t : Cursor) :=
  (token s).text = "module" ∧ ∃ stop, ModuleName (advance s) name stop ∧
    (token stop).text = "<eof>" ∧ advance stop = t

theorem moduleDeclaration_iff : Reads FileImport.moduleDeclaration s name t ↔ Module s name t := by
  simp [FileImport.moduleDeclaration,Module,moduleName_iff,and_assoc,exists_and_left]
  simp [←and_assoc,exists_and_right]

open Vive.Source.Rows (Row Extent)

def Written (shape : Cursor → α → Cursor → Prop) (path text : String) (r : Row) (value : α) (skip : Extent) :=
  ∃ chars tokens stop rest, Text.Suffix text r.slice.startPos.byteIdx chars ∧
    Scanned r.slice.startPos.byteIdx (.atPosition r.number 1) 0 chars #[] tokens stop ∧
    shape {path,tokens} value rest ∧ skip = r.after.extent stop

abbrev WrittenGroup := Written Group

theorem moduleRow_iff (pos : File.Authored text r) :
    FileImport.moduleRow path r = .ok (name,skip) ↔ Written Module path text r name skip := by
  simp only [FileImport.moduleRow,read_iff pos,Read,finish_iff,moduleDeclaration_iff,Written]

theorem group_iff (pos : File.Authored text r) :
    FileImport.readRow path r = .ok (deps,skip) ↔ WrittenGroup path text r deps skip := by
  simp only [FileImport.readRow,read_iff pos,Read,finish_iff,declaration_iff,WrittenGroup,Written]

theorem Written.resume (h : Written shape path text r value skip)
    (pos : File.Authored text r) (src : File.CursorAt text r.after) :
    File.CursorAt text (r.after.advance skip) := by
  obtain ⟨_,_,_,_,suffix,scan,_,rfl⟩ := h
  exact scan.resume suffix pos src

end ViveProofs.CoreSyntax.Import
