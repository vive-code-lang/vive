-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! Structured syntax retains each condition and traversal header.
    Direct lexical children receive ordinals in declaration order.
    They form a path from the enclosing block to any lifted body. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)

inductive Repetition where
  | times (count : Phrase)
  | post (test : Phrase)

inductive Flow where
  | atom (words : Phrase)
  | label (token : Part)
  | scope (body : List Flow)
  | tasks (head : Part) (jobs : List Phrase) (yes no : List Flow)
  | letFn (header : Phrase) (body : List Flow)
  | dispatch (site : Site) (subject : Phrase) (arms : List Flow)
  | arm (pattern : Phrase) (body : List Flow)
  | ambient (body : List Flow)
  | openRecord (site : Site) (header : Phrase) (body : List Flow)
  | choose (site : Site) (test : Phrase) (yes no : List Flow)
  | loop (site : Site) (test : Phrase) (body : List Flow)
  | each (site : Site) (header : Phrase) (body : List Flow)
  | repeatBody (site : Site) (ending : Repetition) (body : List Flow)
  | retry (site : Site) (body : List Flow)
  | handler (site : Site) (body : List Flow)
  | fallback (site : Site) (miss evaluation : Phrase)
  | recover (name : String)

structure Sites where
  children : Array (List Flow) := #[]
  headers : Array Phrase := #[]
  statements : Array Phrase := #[]
  tests : Array Phrase := #[]

abbrev Sites.mentions (s : Sites) (site : Site) :=
  ∃ phrase ∈ s.statements.toList ++ s.tests.toList ++ s.headers.toList, ∃ t ∈ phrase, t.val.toSite = site

def Sites.exits (s : Sites) := s.statements.filter writtenExit

private def walk : List Flow → Sites → Sites
  | [], seen => seen
  | f :: fs, seen =>
    let next := match f with
      | .atom words => {seen with statements := seen.statements.push words}
      | .fallback _ miss evaluation => {seen with statements := (seen.statements.push miss).push evaluation}
      | .letFn _ body => {seen with children := seen.children.push body}
      | .each _ header body => walk body {seen with headers := seen.headers.push header}
      | .tasks head jobs yes no =>
        walk no (walk yes {seen with statements := seen.statements ++ ([head] :: jobs).toArray})
      | .choose _ test yes no => walk no (walk yes {seen with tests := seen.tests.push test})
      | .dispatch _ test body =>
        let ts := test.tokens.toArray
        let i? := Surface.Frame.Logical.Layout.Line.valueIndex? ts
        let stmt? := i?.filter fun i => ts[i-1]!.text == "="
        let heads := stmt?.elim seen.statements fun i => seen.statements.push (test.take (i+1))
        walk body {seen with tests := seen.tests.push test,statements := heads}
      | .loop _ test body
      | .repeatBody _ (.times test) body | .repeatBody _ (.post test) body =>
        walk body {seen with tests := seen.tests.push test}
      | .scope body | .ambient body | .openRecord _ _ body | .arm _ body
      | .retry _ body | .handler _ body => walk body seen
      | _ => seen
    walk fs next

def sites (body : List Flow) : Sites := walk body {}

def scopeAt (body : List Flow) : List Nat → Option (List Flow)
  | [] => some body
  | i :: rest => do scopeAt (← (sites body).children[i]?) rest

def FrameOrigin.sites (from_ : FrameOrigin) (scope : List Flow) : Sites :=
  match from_ with
  | .adapter _ | .resident .. | .octets .. | .siblings .. | .relay _ => {}
  | _ => Framed.sites scope

abbrev FrameOrigin.headers (o : FrameOrigin) (scope : List Flow) := (o.sites scope).headers
abbrev FrameOrigin.exits (o : FrameOrigin) (scope : List Flow) := (o.sites scope).exits

private def written (o : FrameOrigin) (scope : List Flow) :=
  let seen := o.sites scope
  (seen.headers,seen.exits)

def HasOrigin (body : List Flow) (p : Program) : Prop :=
  match p.origin with
  | .siblings site _ => (((scopeAt body p.scopePath).map sites).getD {}).mentions site
  | .relay call => (((scopeAt body p.scopePath).map sites).getD {}).mentions call.written.toSite
  | .resident w _ _ =>
    w.header ∈ ((scopeAt body p.scopePath).map (fun scope => (sites scope).statements.toList)).getD []
  | .octets w _ =>
    w.header ∈ ((scopeAt body p.scopePath).map (fun scope => (sites scope).statements.toList)).getD []
  | _ => True

def CompleteSites (body : List Flow) (p : Program) : Prop :=
  (scopeAt body p.scopePath).map (written p.origin) =
    some (p.ranges.map RangeSite.header, p.exits.map ReturnSite.header) ∧ HasOrigin body p

local instance : DecidableEq Surface.Token := fun x y => by
  cases x; cases y
  simp only [Surface.Token.mk.injEq]
  infer_instance

instance (body : List Flow) (p : Program) : Decidable (HasOrigin body p) := by
  unfold HasOrigin
  split <;> infer_instance

instance (body : List Flow) (p : Program) : Decidable (CompleteSites body p) := by
  unfold CompleteSites
  infer_instance

theorem CompleteSites.atScope (h : CompleteSites outer p) :
    ∃ body, scopeAt outer p.scopePath = some body ∧ p.origin.headers body = p.ranges.map RangeSite.header ∧
      p.origin.exits body = p.exits.map ReturnSite.header := by
  obtain ⟨h,_⟩ := h
  cases loc : scopeAt outer p.scopePath with
  | none => simp [loc] at h
  | some body => exact ⟨body, rfl, by simpa [loc,written] using h⟩

end Vive.Compiler.Correspondence.Framed
