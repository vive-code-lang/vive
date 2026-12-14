-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! Resolve each indexed selector against its declared shape. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site)

structure Subscript where
  kind : String
  element : String
  fields : List String
  content : Surface.Frame.ElementKind

structure Selected where
  path : PlacePath
  root : String
  steps : Array Subscript
  ty : String

abbrev Selected.Follows (s : Selected) (p : PlacePath) := s.steps.toList.map Subscript.fields = p.selectors ∧ s.path = p

private def PlacePath.bind : (p : PlacePath) → Read (Option {s // Selected.Follows s p})
  | .root key fields opened => do
    if key.isColumn then return none
    let place := ".".intercalate (key.text :: fields.reverse.map Token.text)
    let root ← name place
    let some ty ← typeOf root | return none
    return some ⟨⟨.root key fields opened,root,#[],ty⟩,rfl,rfl⟩
  | .index p site idx fields => do
    let some ⟨base,known⟩ ← p.bind | return none
    let shapes := (← read).source.environment.shapes
    let some (kind, elem) := (← read).calls.indexedElement? shapes base.ty | return none
    let names := fields.reverse.map Token.text
    let some ty ← liftM (shapes.residentField? elem names ((← read).calls.byteProperty fields.head?)) | return none
    let content := (← read).calls.elementKind kind elem
    return some ⟨{base with path := .index p site idx fields,steps := base.steps.push ⟨kind,elem,names,content⟩,ty},by
      unfold Selected.Follows at *
      simp [selectors,names,known.1]⟩

def PlacePath.resolve (p : PlacePath) : Read (Option Selected) := do
  return (← p.bind).map Subtype.val

theorem PlacePath.resolved (p : PlacePath) (h : (p.resolve.run ctx).run before = .ok (some x,after)) : x.Follows p := by
  obtain ⟨⟨picked,_⟩,_,eq⟩ := Core.Result.bind_ok h
  cases picked with
  | none => cases eq
  | some r => cases eq; exact r.property

def selected? (e : Expr) : Read (Option Selected) := do
  let some path@(.index ..) := PlacePath.parse e | return none
  path.resolve

theorem selected_source (parsed : ((selected? e).run ctx).run before = .ok (some x,after)) :
    PlacePath.parse e = some x.path := by
  unfold selected? at parsed
  split at parsed
  · have same := (PlacePath.resolved _ parsed).2
    rw [same]
    assumption
  · cases parsed

theorem selected_fields (syntax_ : PlacePath.parse e = some (.index p at_ i fs))
    (h : ((selected? e).run ctx).run before = .ok (some x,after)) :
    x.steps.size = p.coordinates.length+1 ∧ ∃ step, x.steps.back? = some step ∧ step.fields = fs.reverse.map Token.text := by
  unfold selected? at h
  rw [syntax_] at h
  have keys := (PlacePath.resolved _ h).1
  change x.steps.toList.map Subscript.fields = p.selectors ++ [fs.reverse.map Token.text] at keys
  constructor
  · simpa [PlacePath.lengths] using congrArg List.length keys
  have last := congrArg List.getLast? keys
  have same : x.steps.back?.map Subscript.fields = some (fs.reverse.map Token.text) := by
    simpa [Array.back?,List.getLast?_eq_getElem?] using last
  exact Option.map_eq_some'.mp same

end Vive.Compiler.Correspondence.Framed

