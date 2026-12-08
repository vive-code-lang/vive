-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Assembly
import ViveProofs.Parser.Family.Block.Capture
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Static.Binding

/-! A raw selector scans the authored line with its physical coordinates.
    Its binder comes from the unexpanded prefix, so an inner binder may
    shadow a name from an enclosing loop. The evaluated initializer and
    condition use the same checked-word grammar as procedure layout. -/
namespace ViveProofs.Parser.Family.Staged
open Vive.Surface
open Vive.Surface.Frame.FamilyAssembly
open Frame.Substitution (Bindings)
open Frame.DeclarationFamily (BookSource)

def Delimited (spec : Cursor → α → Cursor → Prop) (word : String) (start : Cursor) (v : α) (stop : Cursor) :=
  ∃ t, spec start v t ∧ (token t).text = word ∧ advance t = stop

private theorem delimited_iff {p : Parse α} (read : ∀ c v t, Reads p c v t ↔ spec c v t) :
    Pass.finish (p <* expect word) s = .ok (v,t) ↔ Delimited spec word s v t := by
  rw [finish_iff]
  change Reads (p >>= fun x => expect word >>= fun _ => pure x) s v t ↔ _
  simp [read,Delimited,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,name,assign,last,rfl⟩; exact ⟨u,name,assign,last⟩
  · rintro ⟨u,name,assign,last⟩; exact ⟨v,u,name,assign,last,rfl⟩

private theorem take_binder : Pass.finish Frame.StaticWord.binder c = .ok (key,t) ↔
    Delimited (Binder true) "=" c key t := delimited_iff fun _ _ _ => binder_iff

private theorem take_head : Pass.finish (Frame.Family.binders true <* expect "in") c = .ok (head,t) ↔
    Delimited (Head true) "in" c head t := delimited_iff fun _ _ _ => head_iff

private theorem take_family : Pass.finish (Frame.familyHeader (some scope) <* expect "<eof>") c = .ok (f,t) ↔
    Delimited (Header (some scope)) "<eof>" c f t := delimited_iff fun _ _ _ => header_iff

def Supply (books : BookSource) (env : Bindings) (name : String) (codes : Frame.Codes) :=
  if Vive.Identifier.valid name && (env.getD name name).front != '[' then books.get = .ok codes else codes = {}

theorem selectionScope_iff : selectionScope books env name = .ok scope ↔
    ∃ codes, Supply books env name codes ∧ Frame.Family.Scope.inRows codes env = scope := by
  unfold Supply selectionScope
  split <;> simp [Layout.bind_result,pure,Except.pure]

def Starts (path : String) (ts : Array Token) (env : Bindings) (books : BookSource) (previous : Option Bool) (d : Frame.FamilyAssembly.Directive) : Prop :=
  let start : Cursor := {path,tokens:=ts,pos:=2}
  match ts[1]!.text with
  | "let" =>
    ∃ mark t key digits last,
      Delimited (Binder true) "=" start mark t ∧ Layout.Static.Binding books path (bound env ts t.pos) 0 key digits last ∧
      Directive.binding key digits = d
  | "if" =>
    ∃ n, Layout.Static.NamedValue books path ((bound env ts 2).extract 2 (ts.size-1)) ts[0]!.toSite n ∧
      Directive.rows (whenEnabled (n != 0)) (some (n != 0)) = d
  | "else" =>
    (token start).text = "<eof>" ∧ ∃ b, previous = some (!b) ∧ Directive.rows (whenEnabled b) none = d
  | "for" =>
    ∃ head t codes f last, Delimited (Head true) "in" start head t ∧ Supply books env ts[t.pos]!.text codes ∧
      Delimited (Header (some (Frame.Family.Scope.inRows codes env))) "<eof>"
        {path,tokens:=selectionTokens env ts t.pos} f last ∧ Directive.rows f none = d
  | _ => False

def Request (path line : String) (n : Nat) (env : Bindings) (books : BookSource) (previous : Option Bool) (d : Frame.FamilyAssembly.Directive) : Prop :=
  ∃ ts, Scanned path line n ts ∧ Starts path (Frame.rowTemplate ts) env books previous d

theorem read_iff {d : Directive} :
    Frame.FamilyAssembly.read path line n env books previous = .ok d ↔ Request path line n env books previous d := by
  unfold Frame.FamilyAssembly.read Request
  rw [Layout.bind_result]
  simp only [scanned_iff]
  apply exists_congr
  intro ts
  apply and_congr_right
  intro _
  unfold Starts
  split
  all_goals simp only [Layout.bind_result,Prod.exists,selectionScope_iff,take_binder,take_head,take_family,
    Layout.Static.binding_iff,Layout.Static.named_iff,pure,Except.pure,failAt,Except.ok.injEq,reduceCtorEq]
  all_goals simp_all only [exists_and_left]
  · simp [Layout.Static.otherwise_iff,finish_iff]
  constructor
  · rintro ⟨head,t,has,_,⟨codes,ok,rfl⟩,family⟩
    exact ⟨head,t,has,codes,ok,family⟩
  · rintro ⟨head,t,has,codes,ok,family⟩
    exact ⟨head,t,has,_,⟨codes,ok,rfl⟩,family⟩

end ViveProofs.Parser.Family.Staged
