-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Header
import ViveProofs.Parser.Layout.Static.Interval
import ViveProofs.Parser.Layout.Template.Binding

/-! Static directives transform one ordered stream. Enabled branches
    remove the additional indentation of their first body row. Family
    selections substitute each row, recursively expand its directives
    and either enclose it in a block or finish its last logical line. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Level Region Directive scope)

def HasStatic (ts : Array Token) := ∃ t ∈ ts.toList, t.text = "static"

def At (ts : Array Token) (i : Nat) :=
  let op := Frame.FamilyDirective.operation ts i
  ts[i]!.text = "static" ∧ (op = "for" ∨ op = "expand" ∨ op = "if" ∨ op = "let" ∨
    (ts[i+1]!.text = "else" ∧ ts[i+1]!.line = ts[i]!.line ∧ (i = 0 ∨ ts[i-1]!.line ≠ ts[i]!.line)))

structure Selected (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (kind : Directive) (first : Nat) (body : Region) : Prop where
  live : i+1 < ts.size
  directive : At ts i
  header : Header codes path ts i kind first
  interval : Extent ts i first body

theorem Selected.indented (s : Selected codes path ts i kind first body) (block : Frame.FamilyDirective.operation ts i ≠ "let") :
    Area ts ts[i]!.column first body := by simpa [Extent,block] using s.interval

theorem Selected.bounds (s : Selected codes path ts i kind first body) :
    i < first ∧ first ≤ body.stop ∧ (first < body.stop → body.stop < ts.size) := ⟨s.header.progress,s.interval.bounds⟩

def removed (ts : Array Token) (i : Nat) (levels : List Level) :=
  ((scope i levels).head?.map Level.removed).getD 0

def anchor (ts : Array Token) (i : Nat) (levels : List Level) :=
  {ts[i]! with column := ts[i]!.column - removed ts i levels}

abbrev rowEnd := Frame.Logical.Rows.stop

def copiedRow (ts : Array Token) (i : Nat) (levels : List Level) :=
  Frame.Logical.Static.written ts i (rowEnd ts i) (removed ts i levels)

theorem rowEnd_progress (live : i+1 < ts.size) : i < rowEnd ts i :=
  (complete (ts:=ts) (i:=i) (by omega)).progress live

def child (ts : Array Token) (i : Nat) (levels : List Level) (body : Region) (test : Option Bool) :=
  Level.mk ts[i]!.column (removed ts i levels + body.shift) body.stop test :: scope i levels

def Choice (head : Token) (i : Nat) (levels : List Level) (test : Option Bool) (enabled : Bool) :=
  match test with
  | some b => b = enabled
  | none => ∃ level, levels.find? (fun (l : Level) => l.column == head.column && l.stop == i) = some level ∧
      level.test = some (!enabled)

structure Pattern where
  source : Array Token
  marker : Token
  anchor : Token
  shift : Nat
  selection : Frame.Family
  splice : Bool
  sources : Array Frame.RowOrigin

def pattern (ts : Array Token) (i : Nat) (levels : List Level) (f : Frame.Family) (first : Nat) (body : Region) (sources : Array Frame.RowOrigin) : Pattern :=
  ⟨ts.extract first body.stop,ts.back!,anchor ts i levels,body.shift + removed ts i levels,
   f,ts[i+1]!.text != "for",sources⟩

def Pattern.Binds (p : Pattern) (row : Array String × Nat) (out : Array Token) :=
  Template.Instantiated p.selection.names row.1 p.shift p.source out (p.selection.origins row.2) p.sources

def Pattern.outer (p : Pattern) (codes : Frame.Family.Scope) :=
  if p.splice then Frame.Logical.Static.copyScope codes p.anchor.line p.source else none

def Pattern.block (p : Pattern) (codes : Frame.Family.Scope) (n : Nat) (ts : Array Token) :=
  let ts := Frame.Logical.Static.copiedBody (p.outer codes) p.anchor.line n ts
  if p.splice then ts.toList.dropLast ++ [p.anchor.toSite.token "\n"]
  else p.anchor.toSite.token "{" :: (ts.toList.dropLast ++ [p.anchor.toSite.token "}"])

theorem Selected.smaller (s : Selected codes path ts i (.family f) first body)
    (bind : (pattern ts i levels f first body codes.sites).Binds values out) :
    (out.push ts.back!).size < ts.size := by
  have bound := Template.Instantiated.bound bind
  change out.size ≤ (ts.extract first body.stop).size at bound
  obtain ⟨head,cell,stop⟩ := s.bounds
  have := s.live
  rw [Array.size_extract] at bound
  rw [Array.size_push]
  omega

mutual

inductive Expansion : Frame.Family.Scope → String → Array Token → Array Token → Prop
  | raw (quiet : ¬HasStatic ts) : Expansion codes path ts ts
  | run (present : HasStatic ts) (walk : Walk codes path ts 0 [] out.toList) : Expansion codes path ts out

inductive Walk : Frame.Family.Scope → String → Array Token → Nat → List Level → List Token → Prop
  | done (last : ts.size ≤ i+1) : Walk codes path ts i levels [ts.back!]
  | plain (live : i+1 < ts.size) (ordinary : ¬At ts i)
      (read : Frame.Logical.Static.Elements.row codes path (copiedRow ts i levels) = .ok row)
      (tail : Walk codes path ts (rowEnd ts i) (scope i levels) xs) :
      Walk codes path ts i levels (row.toList ++ xs)
  | enabled (apply_ : Selected codes path ts i (.condition test) first body)
      (yes : Choice ts[i]! i levels test true)
      (tail : Walk codes path ts first (child ts i levels body test) xs) :
      Walk codes path ts i levels xs
  | disabled (apply_ : Selected codes path ts i (.condition test) first body)
      (no : Choice ts[i]! i levels test false)
      (tail : Walk codes path ts body.stop (child ts i levels body test) xs) :
      Walk codes path ts i levels xs
  | family (apply_ : Selected codes path ts i (.family f) first body)
      (copies : Copies codes path (pattern ts i levels f first body codes.sites) f.rows.zipIdx.toList chunks)
      (tail : Walk codes path ts body.stop (scope i levels) xs) :
      Walk codes path ts i levels (chunks ++ xs)

inductive Copies : Frame.Family.Scope → String → Pattern → List (Array String × Nat) → List Token → Prop
  | nil : Copies codes path p [] []
  | cons (bind : p.Binds row bound)
      (nested : Expansion codes path (bound.push p.marker) body)
      (more : Copies codes path p rest tail) :
      Copies codes path p (row :: rest) (p.block codes row.2 body ++ tail)
end

end ViveProofs.Parser.Layout.Static
