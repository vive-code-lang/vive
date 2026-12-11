-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Mixed

/-! Each retained physical frame is appended at the point where the
    mixed loader encounters its braced Surface block. The lexical
    inventory preserves earlier entries and indexes this one by the
    exact size of the preceding inventory. -/
namespace ViveProofs.CoreSyntax.Embedded
open Vive.Source (Declaration lineTokens)
open Vive.Source.Rows (Row)
open Vive.Source.Bodies (Context State directive)
open Vive.Surface.Frame (RecordShapes)
open Vive.Surface.Frame.Logical (privateTokens)
open Vive.Core.Result (bind_ok)

abbrev Item := Declaration × Array Vive.Surface.Token × RecordShapes

/-- The opening row is a physical Surface directive. The captured
    statement text consists of its opening brace and LF followed by
    the authored span through the matching closing brace. -/
structure Block (text path : String) (r : Row) (tokens : Array Vive.Surface.Token) : Prop where
  head : lineTokens r.slice = ["surface","frame","{"]
  input : ∃ src last code, Text.Suffix text r.after.byte src ∧ Capture r src true last code ∧
    Grammar.Lexer.Scan true path (.atPosition r.number 1) code.toList (.ok tokens.toList)

structure Written (text : String) (ctx : Context) (r : Row) (s : State) (i : Nat) (item : Item) : Prop where
  index : i = s.embedded.frames.size
  owner : s.blocks.current = some item.1 ∧ item.1.procedure.isSome = true ∧ item.1.body.isEmpty = true
  physical : ¬item.1.isTypedAssembly
  shapes : s.blocks.shapes = item.2.2
  tokens : ∃ raw, Block text ctx.path r raw ∧ item.2.1 = privateTokens ctx.sites raw

private theorem current (hit : directive headers interfaces row decl flag = some (.surface d)) :
    (decl = some d ∧ d.procedure.isSome = true ∧ d.body.isEmpty = true) ∧ ¬d.isTypedAssembly := by
  cases decl <;> simp only [directive,Id.run,pure_bind] at hit
  all_goals repeat' first | split at hit | cases hit
  simp_all

def Carried (s t : State) := t.embedded = s.embedded ∧ t.blocks.current = s.blocks.current

private theorem core (ok : (ctx : Context).elaborate r s d = .ok t) : Carried s t := by
  unfold Context.elaborate at ok
  split at ok <;> (try split at ok) <;> obtain ⟨ds,_,ok⟩ := bind_ok ok <;> cases ok <;> exact ⟨rfl,rfl⟩

private theorem widen (ctx : Context) (items : List Declaration) (ok : items.foldlM (ctx.elaborate r) s = .ok t) :
    Carried s t := by
  induction items generalizing s with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,first,rest⟩ := bind_ok ok
    exact ⟨(ih rest).1.trans (core first).1,(ih rest).2.trans (core first).2⟩

theorem declarations (ctx : Context) (items : Array Declaration) (ok : items.foldlM (ctx.elaborate r) s = .ok t) :
    Carried s t := by
  rw [←Array.foldlM_toList] at ok
  exact widen ctx _ ok

theorem logical (event : File.LogicalStep text ctx r s t skip) :
    t.embedded = s.embedded ∧ ∀ d, t.blocks.current = some d → ¬d.isTypedAssembly → s.blocks.current = some d := by
  simp only [File.LogicalStep] at event
  split at event
  · obtain ⟨_,rfl,_⟩ := event
    refine ⟨rfl,?_⟩
    intro d eq prior
    cases Option.some.inj eq
    contradiction
  split at event
  · obtain ⟨_,_,rfl,_⟩ := event
    exact ⟨rfl,fun _ found _ => found⟩
  · obtain ⟨_,_,_,_,_,rfl,_⟩ := event
    exact ⟨rfl,fun _ found _ => found⟩

private theorem emitting (x : EmbeddedStep ctx row src s d t skip) (suffix : Text.Suffix text row.after.byte src)
    (selected : (s.blocks.current = some d ∧ d.procedure.isSome = true ∧ d.body.isEmpty = true) ∧ ¬d.isTypedAssembly)
    (retain : ctx.retain = true) (at_ : t.embedded.frames[i]? = some item) :
    s.embedded.frames[i]? = some item ∨ Written text ctx row s i item := by
  obtain ⟨mode,dest,last,body,opening,span,act,_⟩ := x
  cases mode
  · obtain ⟨_,rfl⟩ := act
    exact .inl at_
  · simp only [Payload,if_true,retain] at act
    obtain ⟨ts,scan,rfl⟩ := act
    simp only [pushed,Array.getElem?_push] at at_
    split at at_
    · rename_i next
      cases at_
      refine .inr ⟨next,selected.1,selected.2,rfl,ts,⟨?_,src,last,body,suffix,span,scan⟩,rfl⟩
      generalize lineTokens row.slice = words at opening ⊢
      cases opening
      rfl
    · exact .inl at_

theorem step_origin (event : File.Event text ctx r s t skip) (keep : ctx.retain = true)
    (item : Item) (at_ : t.embedded.frames[i]? = some item) :
    s.embedded.frames[i]? = some item ∨ Written text ctx r s i item := by
  unfold File.Event at event
  split at event
  · obtain ⟨⟨_,_,_,_,rfl⟩,_⟩ := event
    exact .inl at_
  · rename_i d chose
    obtain ⟨_,src,block⟩ := event
    exact emitting block src (current chose) keep at_
  · dsimp only at event
    split at event
    · contradiction
    obtain ⟨_,_,rfl,_⟩ := event
    exact .inl at_
  · exact .inl (by rwa [(logical event).1] at at_)
  · exact .inl (by rwa [(declarations ctx _ event.1).1] at at_)
  all_goals first
    | obtain ⟨rfl,_⟩ := event; exact .inl at_
    | obtain ⟨_,_,rfl,_⟩ := event; exact .inl at_

end ViveProofs.CoreSyntax.Embedded
