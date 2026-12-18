-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Named.Signature
import ViveProofs.Parser.Family.Named.Range

/-! An application resolves its callee in the current environment,
    checks the template context and reads one constant per formal.
    The bindings associate corresponding positions in these lists. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (TemplateScope DeclarationFamily TemplateInput RowOrigin)
open Frame.DeclarationFamily (Use Operand DefaultInput bound call collect)

namespace Declared

def invocation (statements : Bool) := if statements then "expand" else "instantiate"

abbrev paren (origin : Option RowOrigin) (s : Cursor) :=
  Frame.DeclarationFamily.argumentList origin (token s)

theorem paren_token (h : paren origin s) : (token s).text = "(" :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def opening (left : Bool) (s : Cursor) := if left then advance s else s

theorem opening_span : Span s (opening left s) := by
  unfold opening; split
  · exact .advance
  · exact .refl

def Supplied (origin : Option Frame.RowOrigin) (params : Array Frame.TemplateFormal) (s : Cursor) (xs : List Operand) (t : Cursor) :=
  let left := paren origin s
  ∃ u, Arranged origin left params.toList (opening left s) xs u ∧ Required left ")" u t

theorem supplied_iff : Reads (Frame.DeclarationFamily.operands params origin) s xs t ↔ Supplied origin params s xs t := by
  unfold Frame.DeclarationFamily.operands Supplied paren
  cases left : Frame.DeclarationFamily.argumentList origin (token s) <;>
    simp [left,opening,arranged_iff,Required,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,cells,close,eq,rfl⟩; exact ⟨u,cells,close,eq⟩
  · rintro ⟨u,cells,close,eq⟩; exact ⟨_,u,cells,close,eq,rfl⟩

/-- The position of a captured default counts only preceding captures. -/
def omittedInputs (n : Nat) : List Operand → List DefaultInput
  | [] => []
  | x::xs =>
    let rest := omittedInputs (if x.input.captured then n+1 else n) xs
    if x.begin_.pos == x.last.pos then
      ⟨x.key,x.text,if x.input.captured then some n else none⟩ :: rest
    else rest

/-- The initializer of each omitted capture updates its own formal,
    including when syntax and place inputs alternate. -/
theorem omitted_slot (d : DefaultInput) (member : d ∈ omittedInputs n xs) (saved : d.captureIndex? = some i) :
    n ≤ i ∧ ((xs.filterMap Operand.capture?)[i-n]?).map (·.formal) = some d.key := by
  induction xs generalizing n with
  | nil => simp [omittedInputs] at member
  | cons x xs ih =>
    have seen : d = ⟨x.key,x.text,if x.input.captured then some n else none⟩ ∨
        d ∈ omittedInputs (if x.input.captured then n+1 else n) xs := by
      rw [omittedInputs] at member
      split at member
      · exact List.mem_cons.mp member
      · exact .inr member
    rcases seen with rfl | later
    · cases form : x.input <;> simp [form,TemplateInput.captured] at saved
      subst i
      simp [Operand.capture?,form,List.filterMap_cons]
    · cases form : x.input <;> simp [form,TemplateInput.captured] at later
      · simpa [List.filterMap_cons,Operand.capture?,form] using ih later
      · obtain ⟨le,hit⟩ := ih later
        refine ⟨by omega,?_⟩
        rw [show i-n = (i-(n+1))+1 by omega]
        simpa [List.filterMap_cons,Operand.capture?,form] using hit

private theorem gathered (origin : Option RowOrigin) (u : Use) (xs : List Operand) :
    xs.foldl (collect origin) u =
      {u with
        bindings := u.bindings.insertMany (xs.map fun x => (x.key,x.text))
        keys := (xs.foldl (collect origin) u).keys
        values := (u.values.toList ++ xs.filterMap Operand.capture?).toArray
        omitted := (omittedInputs u.values.size xs).reverse ++ u.omitted} := by
  induction xs generalizing u with
  | nil => cases u; simp [omittedInputs]
  | cons x xs ih =>
    conv => lhs; rw [List.foldl_cons, ih]
    simp only [List.map_cons,Std.HashMap.insertMany_cons,List.foldl_cons,List.filterMap_cons]
    cases h : x.input <;> by_cases blank : x.begin_.pos = x.last.pos <;>
      simp [collect,omittedInputs,Operand.capture?,TemplateInput.captured,Id.run,h,blank,List.append_assoc]

def initial (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin) : Use := {
  name,family
  bindings := Std.HashMap.ofList (args.map fun x => (x.key,x.text))
  keys := (args.foldl (collect origin) {name,family,bindings := {}}).keys
  values := (args.filterMap Operand.capture?).toArray
  omitted := omittedInputs 0 args }

@[simp] theorem input_keys (f args) :
    (Frame.DeclarationFamily.inputs f args).map (·.key) = args.map (·.key) := by
  unfold Frame.DeclarationFamily.inputs
  split <;> simp [Function.comp_def]

@[simp] theorem input_text (f args) :
    (Frame.DeclarationFamily.inputs f args).map Operand.text = args.map Operand.text := by
  unfold Frame.DeclarationFamily.inputs
  split <;> simp [Function.comp_def]

/-- Every registered capture and default retains its original input order. -/
theorem bound_parts (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin) :
    let raw := initial name family (Frame.DeclarationFamily.inputs family args) origin
    bound name family args origin = if family.statements || family.immediate then raw else raw.completed.selectedInputs := by
  unfold bound
  rw [gathered]
  simp [initial] <;> rfl

/-- Input resolution preserves the selected template and its runtime captures. -/
theorem resolved_inputs {u v : Use} (h : u.resolveInputs fs books root line path = .ok v) :
    v = {u with bindings := v.bindings,keys := v.keys} := by
  unfold Use.resolveInputs at h
  split at h
  · unfold Use.fillConstants at h
    obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok h
    dsimp only at done
    split at done <;> cases done <;> rfl
  · cases h; rfl

def Arguments (fs : TemplateScope) (origin : Option Frame.RowOrigin) (s : Cursor) (out : Use) (t : Cursor) :=
  ∃ xs, Supplied origin out.family.parameters s xs t ∧
    out = {bound out.name out.family xs origin with keys := out.keys} ∧
    (bound out.name out.family xs origin).callKeys fs s.path = .ok out.keys

def Bound (origin : Option Frame.RowOrigin) (fs : TemplateScope) (statements : Bool)
    (name : Token) (s : Cursor) (out : Use) (t : Cursor) :=
  name.text = out.name ∧ fs.at? s.path (TemplateScope.supplier? origin name.column) name.text = some out.family ∧
    out.family.statements = statements ∧ Arguments fs origin s out t

private theorem bound_iff {name : Token} : Reads (Frame.DeclarationFamily.applyTemplate fs kind origin name) s out t ↔
    Bound origin fs kind name s out t := by
  unfold Frame.DeclarationFamily.applyTemplate Bound
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left',exists_eq_left]
  cases hit : fs.at? s.path (TemplateScope.supplier? origin name.column) name.text with
  | none => simp
  | some f =>
    by_cases context : f.statements = kind
    · simp [context,supplied_iff,and_assoc,exists_and_left]
      constructor
      · rintro ⟨xs,u,read,done⟩
        cases selected : (bound name.text f xs origin).callKeys fs s.path with
        | error msg => simp [selected] at done
        | ok keys =>
          simp only [selected,reads_pure] at done
          obtain ⟨rfl,rfl⟩ := done
          have eq := bound_parts name.text f xs origin
          rw [eq]
          cases body : (f.statements || f.immediate) <;> simp only [body,Bool.false_eq_true,↓reduceIte] at eq ⊢ <;>
            exact ⟨rfl,rfl,context,xs,read,by erw [eq],selected⟩
      · rintro ⟨eq,rfl,_,xs,read,chosen,selected⟩
        refine ⟨xs,t,read,?_⟩
        rw [←eq] at selected
        simp only [selected,reads_pure,and_true]
        simpa [eq] using chosen.symm
    · simp [context]; rintro _ rfl ctx; contradiction

def Application (origin : Option Frame.RowOrigin) (fs : TemplateScope) (statements : Bool)
    (s : Cursor) (out : Use) (t : Cursor) :=
  ((token s).text = invocation statements ∧ (token s).lexical ∧ origin.all (·.lexical (token s))) ∧
    ∃ name u, Path (advance s) name u ∧
    Bound origin fs statements (Frame.DeclarationFamily.target origin name) u out t

/-- A different callee needs a mark from the exact root column. A literal
    that happens to look like a generated local keeps its own name. -/
theorem target_choice (origin : Option Frame.RowOrigin) (name : Token) :
    Frame.DeclarationFamily.target origin name = name ∨
    (∃ (row : Frame.RowOrigin) (ref : Frame.FragmentBinding), origin = some row ∧ row.fragmentBinding? name.column = some ref ∧
      Frame.DeclarationFamily.target origin name = {name with text := ref.name}) ∨ ∃ (row : Frame.RowOrigin) (key : String) (width : Nat),
      origin = some row ∧ row.privateMark? name.column (name.text.takeWhile (· != '.')) = some {width,spelling? := some key} ∧
      Frame.DeclarationFamily.target origin name = {name with text := Vive.Source.labelName key ++ name.text.drop width} := by
  cases origin with
  | none => exact .inl rfl
  | some row =>
    simp only [Frame.DeclarationFamily.target,Frame.DeclarationFamily.writtenName]
    split
    · rename_i ref proof
      exact .inr (.inl ⟨row,ref,rfl,proof,rfl⟩)
    split
    · exact .inl rfl
    split
    · rename_i width key proof
      exact .inr (.inr ⟨row,key,width,rfl,proof,rfl⟩)
    · exact .inl rfl

/-- The first path token determines the lexical scope even when a private
    place shares its spelling or a nested caller supplied the path. -/
theorem Application.resolves (h : Application origin fs kind s out t) :
    fs.at? s.path (TemplateScope.supplier? origin (token (advance s)).column) out.name = some out.family := by
  obtain ⟨_,n,u,p,key,hit,_⟩ := h
  have site : (Frame.DeclarationFamily.target origin n).toSite = n.toSite := by
    rcases target_choice origin n with same | ⟨_,_,_,_,same⟩ | ⟨_,_,_,_,_,same⟩ <;> rw [same]
  have col := congrArg Site.column (site.trans p.site)
  obtain ⟨_,_,fields,_⟩ := p
  have loc : u.path = s.path := by rw [fields.endCursor]; rfl
  simpa only [Frame.TemplateScope.at?,loc,col,key] using hit

abbrev UseSpec := Application none

theorem call_under : Reads (call fs stmts origin) s out t ↔ Application origin fs stmts s out t := by
  simp [call,Application,invocation,reference_iff,bound_iff,and_assoc,exists_and_left]

theorem call_iff : Reads (call fs stmts) s out t ↔ UseSpec fs stmts s out t := call_under

end Declared

end ViveProofs.Parser.Family
