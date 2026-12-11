-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies
import ViveProofs.CoreSyntax.Embedded.Capture
import ViveProofs.CoreSyntax.File.Reader
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.Surface.Emission.Groups

/-! The module reader dispatches the exact braced span into its value
    or frame path. The retained frame contains the production tokens
    with their original sites. A value body retains its destination,
    physical header line, declaration index and body spelling. -/
namespace ViveProofs.CoreSyntax.Embedded
open Vive.Source (Declaration lineTokens)
open Vive.Source.Bodies (State Context)
open Vive.Source.Rows (Row Extent)
open Vive.Surface (Site)
open Vive.Surface.Frame.Logical (privateTokens)
open Text (Suffix)

inductive Opening : List String → Bool → Option String → Prop where
  | value : Opening ["surface","{"] false none
  | target : Opening ["surface","->",name,"{"] false (some name)
  | frame : Opening ["surface","frame","{"] true none

def pushed (s : State) (group : Array Declaration) (payload : Vive.Source.Embedded) : State :=
  {s.appendFrame group with blocks.current := none,embedded := payload}

def Payload (ctx : Context) (r last : Row) (s : State) (d : Declaration) (mixed : Bool) (dest : Option String)
    (code : String) (result : State) : Prop :=
  if mixed then
    ∃ ts : Array Vive.Surface.Token, Grammar.Lexer.Scan true ctx.path (.atPosition r.number 1) code.toList (.ok ts.toList) ∧
      if ctx.retain then
        result = pushed s #[d] {s.embedded with frames := s.embedded.frames.push (d,privateTokens ctx.sites ts,s.blocks.shapes)}
      else
        ∃ ds, Vive.Surface.Frame.lower ctx.path ctx.file d (privateTokens ctx.sites ts) (shapes := s.blocks.shapes)
          (calls := ctx.calls) (tables := ctx.tables) = .ok ds ∧ result = pushed s ds s.embedded
  else
    ctx.requirePlain r.number last.number = .ok () ∧
      result = pushed s #[d] {s.embedded with values := s.embedded.values.push (s.blocks.result.declarations.size,dest,r.number,code)}

/-- The primary and retained helpers keep their order and position in
    the published group. Every omitted helper has a matching definition. -/
theorem Payload.frame_group (run : Payload ctx r last s d true none code t) (emit : ctx.retain = false) :
    ∃ ts : Array Vive.Surface.Token, ∃ ds : Array Declaration,
      Grammar.Lexer.Scan true ctx.path (.atPosition r.number 1) code.toList (.ok ts.toList) ∧
      Vive.Surface.Frame.lower ctx.path ctx.file d (privateTokens ctx.sites ts) (shapes := s.blocks.shapes)
        (calls := ctx.calls) (tables := ctx.tables) = .ok ds ∧
      let group := s.helpers.collect ds
      Surface.Emission.Trace "" (ds.extract 1 ds.size).toList (s.helpers,ds.extract 0 1) group ∧
      t.helpers = group.1 ∧ t.blocks.result.declarations = s.blocks.result.declarations ++ group.2 ∧
      ∀ i, t.blocks.result.declarations[s.blocks.result.declarations.size+i]? = group.2[i]? := by
  simp only [Payload,emit,Bool.false_eq_true,if_true,if_false] at run
  obtain ⟨ts,scan,ds,lower,rfl⟩ := run
  refine ⟨ts,ds,scan,lower,Surface.Emission.sharing ..,rfl,rfl,?_⟩
  let retained := (s.helpers.collect ds).2
  intro i
  change (s.blocks.result.declarations ++ retained)[s.blocks.result.declarations.size+i]? = retained[i]?
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem shape (ctx : Context) (h : ctx.surface row s d = .ok out) :
    ∃ m dest, Opening (lineTokens row.slice) m dest := by
  unfold Context.surface at h
  dsimp only at h
  split at h
  · rename_i eq; rw [eq]; exact ⟨_,_,.value⟩
  · rename_i eq; rw [eq]; exact ⟨_,_,.target⟩
  · rename_i eq; rw [eq]; exact ⟨_,_,.frame⟩
  · cases h

private theorem paired (op : Opening (lineTokens r.slice) mode dest) (ctx : Context)
    (h : ctx.surface r s d = .ok out) : ∃ last code, Vive.Source.Braced.ending r ctx.path mode = .ok (some (last,code)) := by
  generalize eq : lineTokens r.slice = ws at op
  cases op <;> simp only [Context.surface,eq,pure_bind] at h
  all_goals
    obtain ⟨input,read,rest⟩ := Vive.Core.Result.bind_ok h
    cases input
    · cases rest
    · exact ⟨_,_,read⟩

private theorem payload_iff (open_ : Opening (lineTokens r.slice) mode dest)
    (ctx : Context) (stop : Vive.Source.Braced.ending r ctx.path mode = .ok (some (last,code))) :
    ctx.surface r s decl = .ok (t,skip) ↔ Payload ctx r last s decl mode dest code t ∧ skip = r.after.extent last.after := by
  generalize eq : lineTokens r.slice = ws at open_
  cases open_ <;> simp only [Context.surface,eq,pure_bind,stop,Payload]
  case value | target =>
    cases q : ctx.requirePlain r.number last.number <;> simp [q,pushed,bind,Except.bind,pure,Except.pure,eq_comm]
  case frame =>
    simp only [←Grammar.Lexer.lexMixed_ok_iff,Vive.Surface.lexFrame]
    cases keep : ctx.retain <;> simp [Header.bind_iff,pure,Except.pure,pushed]
    all_goals simp [eq_comm,←and_assoc,exists_and_right]

def EmbeddedStep (ctx : Context) (first : Row) (src : List Char) (s : State) (decl : Declaration) (t : State) (skip : Extent) :=
  ∃ mode dest last code, Opening (lineTokens first.slice) mode dest ∧ Capture first src mode last code ∧
    Payload ctx first last s decl mode dest code t ∧ first.after.advance skip = last.after

private theorem advanced (input : Capture first src mode last code) (h : Suffix first.slice.str first.after.byte src) :
    first.after.advance (first.after.extent last.after) = last.after := by
  obtain ⟨_,_,_,_,_,_,_,start,n,_⟩ := input.interval h
  apply File.extent_eq
  · obtain ⟨body,tail,gap,_,trivia,_⟩ := input
    obtain ⟨_,_,_,part,_,_,_,eq⟩ := trivia.endpoint
    rw [eq]
    simp [Row.after]
    omega
  · change first.number ≤ last.number
    omega

theorem surface_iff (at_ : Suffix first.slice.str first.after.byte src) :
    (ctx : Context).surface first s d = .ok (t,skip) ↔ EmbeddedStep ctx first src s d t skip := by
  constructor
  · intro h
    obtain ⟨mode,dest,form⟩ := shape ctx h
    obtain ⟨last,code,stop⟩ := paired form ctx h
    have capture := (ending_iff at_).mp stop
    obtain ⟨out,rfl⟩ := (payload_iff form ctx stop).mp h
    exact ⟨mode,dest,last,code,form,capture,out,advanced capture at_⟩
  · rintro ⟨mode,dest,last,code,form,capture,out,eq⟩
    apply (payload_iff form ctx ((ending_iff at_).mpr capture)).mpr
    refine ⟨out,?_⟩
    rw [←eq]
    cases skip
    simp [Vive.Source.Rows.Cursor.extent,Vive.Source.Rows.Cursor.advance,Nat.add_sub_cancel_left]

theorem surface_at_iff (loc : File.Authored text first) (ctx : Context) :
    ctx.surface first s d = .ok (t,skip) ↔ ∃ src, Suffix text first.after.byte src ∧ EmbeddedStep ctx first src s d t skip := by
  constructor
  · intro h
    obtain ⟨_,_,form⟩ := shape ctx h
    obtain ⟨_,_,read⟩ := paired form ctx h
    obtain ⟨src,start⟩ := following_source loc read
    exact ⟨src,start,(surface_iff (by rwa [loc.source])).mp h⟩
  · rintro ⟨_,start,h⟩
    exact (surface_iff (by rwa [loc.source])).mpr h

/-- A declared procedure awaiting its first body row enters the
    braced path at the Core surface introducer. -/
theorem step_iff (loc : File.Authored text first) (ctx : Context) (s : State) (d : Declaration)
    (cur : s.blocks.current = some d) (proc : d.procedure.isSome) (empty : d.body.isEmpty)
    (physical : ¬d.isTypedAssembly) (intro_ : Vive.Source.Braced.starts first.slice) :
    ctx.step first s = .ok (t,skip) ↔ ∃ src, Suffix text first.after.byte src ∧ EmbeddedStep ctx first src s d t skip := by
  have chosen : Vive.Source.Bodies.directive ctx.headers ctx.interfaces first s.blocks.current ctx.surfaceNotes = some (.surface d) := by
    simp [Vive.Source.Bodies.directive,cur,proc,empty,intro_,physical,Id.run]
  simp only [Context.step,chosen]
  exact surface_at_iff loc ctx

end ViveProofs.CoreSyntax.Embedded
