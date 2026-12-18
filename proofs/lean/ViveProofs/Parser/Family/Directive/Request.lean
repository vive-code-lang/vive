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

private theorem invalid_initial {key : String} (bad : ¬ Grammar.Lexical.Initial key.front) :
    Vive.Identifier.valid key = false :=
  Bool.eq_false_iff.mpr fun valid => bad ((Grammar.Lexical.name_iff _).mp valid).initial

/-- Quoting or interpolating a whole collection preserves the canonical
    input slot, its decoded catalog spelling and every other token. -/
theorem whole_binding {ts : Array Token} {env : Bindings} {i : Nat}
    (live : i < ts.size) (marked : Frame.Family.bracedName ts[i]!.text || Frame.quotedName ts[i]!.text)
    (done : ts[i+1]?.any fun t => t.text == "<eof>" || t.text == "(")
    (supplied : env[Frame.slotName ts[i]!.text]? = some value) :
    let key := Frame.slotName ts[i]!.text
    let s := selector sources env ts i
    s.tokens[i]? = some {ts[i]! with text := key} ∧ s.env[key]? = some value ∧
      s.env[Vive.Source.memberName key]? = some value ∧ ∀ j : Nat, i ≠ j → s.tokens[j]? = ts[j]? := by
  have invalid : Vive.Identifier.valid ts[i]!.text = false := by
    apply invalid_initial
    simp only [Frame.Family.bracedName,Frame.Family.inBraces,Frame.quotedName,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq] at marked
    rcases marked with ⟨⟨brace,_⟩,_⟩ | ⟨quote,_⟩
    · rw [brace]; unfold Grammar.Lexical.Initial; decide
    · rw [quote]; unfold Grammar.Lexical.Initial; decide
  simp only [selector,invalid,marked,done,supplied,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  refine ⟨Array.getElem?_setIfInBounds_self_of_lt live, ?_, by simp, ?_⟩
  · simp [Std.HashMap.getElem?_insert,supplied]
  · exact fun j ne => Array.getElem?_setIfInBounds_ne ne

def Supply (books : BookSource) (env : Bindings) (name : String) (computed : Bool) (codes : Frame.Codes) :=
  if computed || (Vive.Identifier.valid name true || name.front == '`' || Frame.Family.pathCell name true) &&
      (env.getD name name).front != '[' then books.get = .ok codes else codes = {}

theorem selectionScope_iff : selectionScope books env name computed = .ok scope ↔
    ∃ codes, Supply books env name computed codes ∧ Frame.Family.Scope.inRows codes env = scope := by
  unfold Supply selectionScope Frame.Family.namedSource
  split <;> simp [Layout.bind_result,pure,Except.pure]

theorem quotedScope_iff (root : name.front = '`') (named : (env.getD name name).front ≠ '[') :
    selectionScope books env name computed = .ok scope ↔
      ∃ codes, books.get = .ok codes ∧ Frame.Family.Scope.inRows codes env = scope := by
  rw [selectionScope_iff]
  simp [Supply,root,named]

def Input (env : Bindings) (s start : Cursor) (arg : Option String) :=
  let key := s.tokens[s.pos]!.text
  let src := env.getD key ""
  if src.front == '[' && s.tokens[s.pos+1]?.any (·.text == "<eof>") then
    ∃ tokens, lex key src 1 = .ok tokens ∧ {path := key,tokens} = start ∧ some key = arg
  else s = start ∧ none = arg

theorem selectionInput_iff : selectionInput env s = .ok (start,arg) ↔ Input env s start arg := by
  unfold Input selectionInput
  dsimp only
  split <;> simp [Layout.bind_result,pure,Except.pure]

/-- A whole list has its own token stream. Inline selectors use the
    authored row after binding the selector, leaving the prefix intact. -/
def Loop (books : BookSource) (path : String) (ts : Array Token) (env : Bindings) (f : Frame.Family) (sources : Array Frame.RowOrigin := #[]) :=
  ∃ b t codes start arg rows last selected, LoopHead true false {path,tokens:=ts} b t ∧
    let s := selector sources env ts t.pos
    Supply books s.env s.tokens[t.pos]!.text (Frame.Family.Range.computed s.tokens t.pos) codes ∧
    Input s.env {t with tokens:=s.tokens} start arg ∧
    let scope := some (Frame.Family.Scope.inRows codes s.env)
    HeaderRows scope b.tuple b.fields.size start rows last ∧ (token last).text = "<eof>" ∧
      Delivered scope b start last rows selected ∧ {selected with argument? := arg} = f

theorem loop_iff : Frame.FamilyDirective.loop books path ts env sources = .ok f ↔ Loop books path ts env f sources := by
  unfold Frame.FamilyDirective.loop loopInput selectLoop Loop
  simp only [Layout.bind_result,Prod.exists,selectionScope_iff,selectionInput_iff,end_check,delivered_iff]
  simp only [finish_iff,loopHead_iff,pure,Except.pure,Except.ok.injEq,exists_and_left]
  constructor
  · rintro ⟨b,t,head,rest⟩
    have same : t.tokens = ts := head.span.tokens
    rw [same] at rest
    obtain ⟨_,⟨codes,ok,rfl⟩,start,arg,src,sel,_,⟨u,⟨rows,tail,delivery⟩,eof,_⟩,eq⟩ := rest
    exact ⟨b,t,head,codes,ok,start,arg,src,rows,u,tail,eof,sel,delivery,eq⟩
  · rintro ⟨b,t,head,codes,ok,start,arg,src,rows,u,tail,eof,sel,delivery,eq⟩
    refine ⟨b,t,head,?_⟩
    have same : t.tokens = ts := head.span.tokens
    rw [same]
    exact ⟨_,⟨codes,ok,rfl⟩,start,arg,src,sel,_,⟨u,⟨rows,tail,delivery⟩,eof,rfl⟩,eq⟩

def Starts (path : String) (ts : Array Token) (env : Bindings) (books : BookSource) (previous : Option Bool) (d : Frame.FamilyDirective.Action)
    (sources : Array Frame.RowOrigin := #[]) : Prop :=
  let start : Cursor := {path,tokens:=ts,pos:=2}
  match Frame.FamilyDirective.operation ts 0 with
  | "let" =>
    ∃ key t text, Layout.Static.BindingPrefix path ts 0 key t ∧
      Layout.Static.Initializer {codes := books} path (operands sources env ts t.pos) ts[0]!.toSite text ∧
      Action.binding key text = d
  | "if" =>
    ∃ n, Layout.Static.NamedValue {codes := books} path (operands sources env ts 2) ts[0]!.toSite n ∧
      n.boolean ∧ Action.rows (whenEnabled (n.number != 0)) (some (n.number != 0)) = d
  | "else" =>
    (token start).text = "<eof>" ∧ ∃ b, previous = some (!b) ∧ Action.rows (whenEnabled b) none = d
  | "for" => ∃ f, Loop books path ts env f sources ∧ Action.rows f none = d
  | _ => False

def Request (path line : String) (n : Nat) (env : Bindings) (books : BookSource) (previous : Option Bool) (d : Frame.FamilyDirective.Action)
    (sources : Array Frame.RowOrigin := #[]) : Prop :=
  ∃ ts, Scanned path line n ts ∧ Starts path (Frame.rowTemplate ts) env books previous d sources

def directive (path) (input : Except String (Array Token)) (env books previous sources) :=
  input >>= fun ts => readTokens path ts env books previous sources

theorem read_iff {d : Action} :
    directive path (Frame.rowTemplate <$> lex path line n) env books previous sources = .ok d ↔ Request path line n env books previous d sources := by
  unfold directive Request
  rw [bind_map_left,Layout.bind_result]
  simp only [scanned_iff]
  apply exists_congr
  intro ts
  apply and_congr_right
  intro _
  unfold Starts readTokens
  split
  all_goals simp only [Layout.bind_result,Prod.exists,Layout.Static.binder_iff,loop_iff,
    Layout.Static.initializer_iff,Layout.Static.named_iff,Layout.Static.condition_iff,
    and_assoc,exists_and_left,exists_eq_left',pure,Except.pure,failAt,Except.ok.injEq,reduceCtorEq]
  all_goals simp_all only [exists_and_left]
  simp [Layout.Static.otherwise_iff,finish_iff]

end ViveProofs.Parser.Family.Staged
