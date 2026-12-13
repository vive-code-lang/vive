-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Control
import ViveProofs.Parser.Family.Block.Capture
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Static.Binding

/-! A raw selector scans the authored line with its physical coordinates.
    Its binder comes from the unexpanded prefix, so an inner binder may
    shadow a name from an enclosing loop. Initializers and conditions use
    the same readers as procedure layout. -/
namespace ViveProofs.Parser.Family.Staged
open Vive.Surface
open Vive.Surface.Frame.FamilyDirective
open Frame.Substitution (Bindings)
open Frame.DeclarationFamily (BookSource)

def Supply (books : BookSource) (env : Bindings) (name : String) (computed : Bool) (codes : Frame.Codes) :=
  if computed || Vive.Identifier.valid name && (env.getD name name).front != '[' then books.get = .ok codes else codes = {}

theorem selectionScope_iff : selectionScope books env name computed = .ok scope ↔
    ∃ codes, Supply books env name computed codes ∧ Frame.Family.Scope.inRows codes env = scope := by
  unfold Supply selectionScope
  split <;> simp [Layout.bind_result,pure,Except.pure]

/-- The binder belongs to the authored prefix. Only the selector at the
    returned cursor sees the enclosing row's parameter values. -/
def Loop (books : BookSource) (path : String) (ts : Array Token) (env : Bindings) (f : Frame.Family) :=
  ∃ b t codes rows last, LoopHead true false {path,tokens:=ts} b t ∧
    Supply books env (selectionTokens env ts t.pos)[t.pos]!.text (Frame.Family.Range.computed (selectionTokens env ts t.pos) t.pos) codes ∧
    let scope := some (Frame.Family.Scope.inRows codes env)
    let start := {t with tokens:=selectionTokens env ts t.pos}
    HeaderRows scope b.tuple b.fields.size start rows last ∧ (token last).text = "<eof>" ∧
      Delivered scope b start last rows f

theorem loop_iff : Frame.FamilyDirective.loop books path ts env = .ok f ↔ Loop books path ts env f := by
  unfold Frame.FamilyDirective.loop Loop
  simp only [Layout.bind_result,Prod.exists,selectionScope_iff,end_check,delivered_iff]
  simp only [finish_iff,loopHead_iff,pure,Except.pure,Except.ok.injEq,exists_and_left]
  constructor
  · rintro ⟨b,t,head,_,⟨codes,ok,rfl⟩,_,_,⟨u,⟨rows,tail,delivery⟩,eof,_⟩,rfl⟩
    exact ⟨b,t,head,codes,ok,rows,u,tail,eof,delivery⟩
  · rintro ⟨b,t,head,codes,ok,rows,u,tail,eof,delivery⟩
    exact ⟨b,t,head,_,⟨codes,ok,rfl⟩,f,_,⟨u,⟨rows,tail,delivery⟩,eof,rfl⟩,rfl⟩

def Starts (path : String) (ts : Array Token) (env : Bindings) (books : BookSource) (previous : Option Bool) (d : Frame.FamilyDirective.Action) : Prop :=
  let start : Cursor := {path,tokens:=ts,pos:=2}
  match Frame.FamilyDirective.operation ts 0 with
  | "let" =>
    ∃ key t text, Layout.Static.BindingPrefix path ts 0 key t ∧
      Layout.Static.Initializer books path (operands env ts t.pos) ts[0]!.toSite text ∧
      Action.binding key text = d
  | "if" =>
    ∃ n, Layout.Static.NamedValue books path (operands env ts 2) ts[0]!.toSite n ∧
      n.boolean ∧ Action.rows (whenEnabled (n.number != 0)) (some (n.number != 0)) = d
  | "else" =>
    (token start).text = "<eof>" ∧ ∃ b, previous = some (!b) ∧ Action.rows (whenEnabled b) none = d
  | "for" => ∃ f, Loop books path ts env f ∧ Action.rows f none = d
  | _ => False

def Request (path line : String) (n : Nat) (env : Bindings) (books : BookSource) (previous : Option Bool) (d : Frame.FamilyDirective.Action) : Prop :=
  ∃ ts, Scanned path line n ts ∧ Starts path (Frame.rowTemplate ts) env books previous d

theorem read_iff {d : Action} :
    Frame.FamilyDirective.read path line n env books previous = .ok d ↔ Request path line n env books previous d := by
  unfold Frame.FamilyDirective.read Request
  rw [Layout.bind_result]
  simp only [scanned_iff]
  apply exists_congr
  intro ts
  apply and_congr_right
  intro _
  unfold Starts
  split
  all_goals simp only [Layout.bind_result,Prod.exists,Layout.Static.binder_iff,loop_iff,
    Layout.Static.initializer_iff,Layout.Static.named_iff,Layout.Static.condition_iff,
    and_assoc,exists_and_left,exists_eq_left',pure,Except.pure,failAt,Except.ok.injEq,reduceCtorEq]
  all_goals simp_all only [exists_and_left]
  simp [Layout.Static.otherwise_iff,finish_iff]

end ViveProofs.Parser.Family.Staged
