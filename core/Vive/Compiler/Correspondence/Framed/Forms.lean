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
  | letFn (header : Phrase) (body : List Flow)
  | dispatch (site : Site) (subject : Phrase) (arms : List Flow)
  | arm (pattern : Phrase) (body : List Flow)
  | openRecord (site : Site) (header : Phrase) (body : List Flow)
  | choose (site : Site) (test : Phrase) (yes no : List Flow)
  | loop (site : Site) (test : Phrase) (body : List Flow)
  | each (site : Site) (header : Phrase) (body : List Flow)
  | repeatBody (site : Site) (ending : Repetition) (body : List Flow)
  | retry (site : Site) (body : List Flow)
  | handler (site : Site) (body : List Flow)
  | recover (name : String)

structure Sites where
  children : Array (List Flow) := #[]
  headers : Array Phrase := #[]

private def walk : List Flow → Sites → Sites
  | [], seen => seen
  | f :: fs, seen =>
    let next := match f with
      | .letFn _ body => {seen with children := seen.children.push body}
      | .each _ header body => walk body {seen with headers := seen.headers.push header}
      | .choose _ _ yes no => walk no (walk yes seen)
      | .scope body | .openRecord _ _ body | .arm _ body | .dispatch _ _ body
      | .repeatBody _ _ body | .loop _ _ body | .retry _ body | .handler _ body => walk body seen
      | _ => seen
    walk fs next

def sites (body : List Flow) : Sites := walk body {}

def scopeAt (body : List Flow) : List Nat → Option (List Flow)
  | [] => some body
  | i :: rest => do scopeAt (← (sites body).children[i]?) rest

def FrameOrigin.headers (from_ : FrameOrigin) (scope : List Flow) : Array Phrase :=
  match from_ with
  | .adapter _ => #[]
  | _ => (sites scope).headers

def CompleteHeaders (body : List Flow) (p : Program) : Prop :=
  (scopeAt body p.scopePath).map p.origin.headers = some (p.ranges.map RangeSite.header)

local instance : DecidableEq Surface.Site := fun x y => by
  cases x; cases y
  simp only [Surface.Site.mk.injEq]
  infer_instance

local instance : DecidableEq Surface.Token := fun x y => by
  cases x; cases y
  simp only [Surface.Token.mk.injEq]
  infer_instance

instance (body : List Flow) (p : Program) : Decidable (CompleteHeaders body p) := by
  unfold CompleteHeaders
  infer_instance

theorem CompleteHeaders.atScope (h : CompleteHeaders outer p) :
    ∃ body, scopeAt outer p.scopePath = some body ∧ p.origin.headers body = p.ranges.map RangeSite.header := by
  unfold CompleteHeaders at h
  cases loc : scopeAt outer p.scopePath with
  | none => simp [loc] at h
  | some body => exact ⟨body, rfl, by simpa [loc] using h⟩

end Vive.Compiler.Correspondence.Framed
