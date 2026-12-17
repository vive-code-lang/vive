-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Header
import ViveProofs.Parser.Layout.Static.Interval
import ViveProofs.Parser.Layout.Template.Scopes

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
  interval : Extent codes ts i first body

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
  Level.mk ts[i]!.column (removed ts i levels + body.shift) body.stop test none :: scope i levels

def Choice (head : Token) (i : Nat) (levels : List Level) (test : Option Bool) (enabled : Bool) :=
  match test with
  | some b => b = enabled
  | none => ∃ level, levels.find? (fun (l : Level) => l.column == head.column && l.stop == i) = some level ∧
      level.test = some (!enabled)

abbrev Outer := Option Frame.RowBinding.Context

structure Pattern where
  source : Array Token
  marker : Token
  anchor : Token
  shift : Nat
  selection : Frame.Family
  splice : Bool
  scope : Frame.Family.Scope
  first : Nat
  parent : Outer
  inputs : List (String × String)

def pattern (pending : Outer) (ts : Array Token) (i : Nat) (levels : List Level) (f : Frame.Family) (first : Nat) (body : Region) (scope : Frame.Family.Scope) : Pattern :=
  let inputs := Frame.RowBinding.inputSlots scope.sites (pending.elim ts (·.template)) i f.names ts
  ⟨ts.extract first body.stop,ts.back!,anchor ts i levels,body.shift + removed ts i levels,
   f,ts[i+1]!.text != "for",scope,first,pending.map (·.enter i f.names inputs),inputs⟩

def Pattern.raw (p : Pattern) :=
  p.parent.elim p.source fun enclosing => enclosing.body p.first p.source p.selection.names p.scope.sites p.inputs

/-- The number of operands already emitted is the source index. -/
theorem indexed_copy (xs : Array α) (read : Nat → α → β) :
    xs.foldl (fun out t => out.push (read out.size t)) (Array.mkEmpty xs.size) = xs.mapIdx read := by
  have go (items : List α) (acc : Array β) :
      (items.foldl (fun out t => out.push (read out.size t)) acc).toList =
        acc.toList ++ items.mapIdx (fun i => read (acc.size + i)) := by
    induction items generalizing acc with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.mapIdx_cons]
      simp [Nat.add_assoc,Nat.add_comm 1]
  apply Array.toList_inj.mp
  rw [← Array.foldl_toList,go,Array.toList_mapIdx]
  change [] ++ xs.toList.mapIdx (fun i => read (0+i)) = _
  simp

/-- A singleton visits its row at index zero. -/
theorem one_row (rows : Array α) (start : β) (step : β → Nat → α → Except String β) :
    (if one : rows.size = 1 then step start 0 rows[0] else Vive.Analysis.Indexed.foldlArrayM rows start step) =
      Vive.Analysis.Indexed.foldlArrayM rows start step := by
  split
  · rename_i one
    obtain ⟨row,rfl⟩ := Array.size_eq_one_iff.mp one
    simp [Vive.Analysis.Indexed.foldlArrayM]
  · rfl

theorem Pattern.length (p : Pattern) : p.raw.size = p.source.size := by
  unfold raw
  cases p.parent <;>
    simp (config := { zeta := false }) only [Frame.RowBinding.Context.body,indexed_copy] <;> simp

def Pattern.lexical (p : Pattern) :=
  Frame.RowBinding.lexical p.parent p.scope p.selection.names p.anchor.line p.inputs

def Pattern.bind (p : Pattern) (row : Array String × Nat) :=
  Frame.RowBinding.apply p.parent p.selection row (Frame.RowBinding.dedent (Frame.rowTemplate p.raw) p.shift) p.lexical

def Pattern.Binds (p : Pattern) (row : Array String × Nat) (out : Array Token) :=
  let selected := p.lexical.boundColumns p.parent p.selection row
  Template.Substituted selected.1 p.shift p.raw out selected.2 {p.lexical with cells := selected.2}

theorem Pattern.bind_iff (p : Pattern) : (p.bind row).1 = out ↔ p.Binds row out :=
  Template.apply_iff

def Pattern.outer (p : Pattern) (codes : Frame.Family.Scope) :=
  if p.selection.rows.size > 1 then Frame.Logical.Static.copyScope codes p.anchor.line p.source else none

def Pattern.repeated (p : Pattern) :=
  Frame.Logical.Static.repeatsCalls p.scope p.anchor.line p.source (p.splice && p.selection.rows.size > 1)

def Pattern.block (p : Pattern) (codes : Frame.Family.Scope) (n : Nat) (ts : Array Token) :=
  let ts := Frame.Logical.Static.copiedBody (p.outer codes) p.anchor.line n ts
  if p.splice then ts.toList.dropLast ++ [p.anchor.toSite.token (if p.repeated then "<splice>" else "\n")]
  else p.anchor.toSite.token "<indent>" :: (ts.toList.dropLast ++ [p.anchor.toSite.token "<dedent>"])

theorem Selected.smaller (s : Selected codes path ts i (.family f) first body)
    (bind : (pattern pending ts i levels f first body codes).Binds values out) :
    (out.push ts.back!).size < ts.size := by
  have bound := Template.Substituted.bound bind
  rw [Pattern.length] at bound
  change out.size ≤ (ts.extract first body.stop).size at bound
  obtain ⟨head,cell,stop⟩ := s.bounds
  have := s.live
  rw [Array.size_extract] at bound
  rw [Array.size_push]
  omega

open Frame.RowBinding (rebind WorkerEdits)

private theorem editBounds (edits : WorkerEdits) (pending : Outer) (ts : Array Token) :
    (edits.apply pending ts).2.size ≤ ts.size ∧ (edits.apply pending ts).2.back? = ts.back? := by
  unfold WorkerEdits.apply
  split
  · exact ⟨Nat.le_refl _,rfl⟩
  · rename_i changed
    have positive : 0 < ts.size := by
      by_cases h : ts.size = 0
      · simp [Array.isEmpty,h] at changed
      · omega
    have kept : (edits.order (ts.size-1)).size ≤ ts.size-1 := by
      unfold WorkerEdits.order
      exact Nat.le_trans Array.size_filter_le (by simp)
    have last : ts.size-1 < ts.size := by omega
    dsimp only
    simp only [Array.size_push, Array.size_map, Array.back?_push]
    exact ⟨by omega,by simp [Array.back!,Array.back?,last,getElem!_pos ts (ts.size-1) last]⟩

theorem rebind_bounds (pending : Outer) (codes : Frame.Family.Scope) (ts : Array Token) :
    (rebind pending codes ts).2.size ≤ ts.size ∧ (rebind pending codes ts).2.back? = ts.back? :=
  editBounds _ pending ts

open Frame.Logical.Static (boundInputs joinedHyphen issuedNames)

theorem boundInputs_bounds (pending : Outer) (codes : Frame.Family.Scope) (ts : Array Token) :
    (boundInputs pending codes ts).2.size ≤ ts.size ∧ (boundInputs pending codes ts).2.back? = ts.back? := by
  have bounds := rebind_bounds pending codes ts
  unfold boundInputs
  cases input : rebind pending codes ts with
  | mk p tokens =>
    simp only [input] at bounds
    dsimp only
    split
    · rename_i marked
      have positive : tokens.size ≠ 0 := by
        intro empty
        simp [Array.size_eq_zero_iff.mp empty] at marked
      have live : tokens.size-1 < tokens.size := by omega
      refine ⟨by simp; omega,?_⟩
      rw [←bounds.2]
      simp only [Array.back?_push]
      simp [Array.back!,Array.back?,live,getElem!_pos tokens (tokens.size-1) live]
    · exact bounds

mutual

inductive Expansion : Outer → Frame.Family.Scope → String → Array Token → Array Token → Prop
  | raw (quiet : ¬HasStatic (boundInputs pending codes ts).2)
      (names : let input := boundInputs pending codes ts
               issuedNames input.1 codes path input.2 0 input.2.size = .ok ()) :
      Expansion pending codes path ts (boundInputs pending codes ts).2
  | run (present : HasStatic (boundInputs pending codes ts).2)
      (walk : Walk (boundInputs pending codes ts).1 codes path (boundInputs pending codes ts).2 0 [] out.toList) :
      Expansion pending codes path ts out

inductive Walk : Outer → Frame.Family.Scope → String → Array Token → Nat → List Level → List Token → Prop
  | done (last : ts.size ≤ i+1) : Walk pending codes path ts i levels [ts.back!]
  | plain (live : i+1 < ts.size) (ordinary : ¬At ts i)
      (read : Frame.Logical.Static.Elements.row pending i (removed ts i levels) codes path (copiedRow ts i levels) = .ok row)
      (tail : Walk pending codes path ts (rowEnd ts i) (scope i levels) xs)
      (names : issuedNames pending codes path ts i (rowEnd ts i) = .ok ()) :
      Walk pending codes path ts i levels (row.toList ++ xs)
  | enabled (apply_ : Selected codes path ts i (.condition test) first body)
      (yes : Choice ts[i]! i levels test true)
      (tail : Walk pending codes path ts first (child ts i levels body test) xs)
      (names : issuedNames pending codes path ts i (rowEnd ts i) = .ok ()) :
      Walk pending codes path ts i levels xs
  | disabled (apply_ : Selected codes path ts i (.condition test) first body)
      (no : Choice ts[i]! i levels test false)
      (tail : Walk pending codes path ts body.stop (child ts i levels body test) xs)
      (names : issuedNames pending codes path ts i (rowEnd ts i) = .ok ()) :
      Walk pending codes path ts i levels xs
  | family (apply_ : Selected codes path ts i (.family f) first body)
      (copies : Copies codes path (pattern pending ts i levels f first body codes) f.rows.toList.zipIdx chunks)
      (tail : Walk pending codes path ts body.stop (scope i levels) xs)
      (names : issuedNames pending codes path ts i (rowEnd ts i) = .ok ()) :
      Walk pending codes path ts i levels (chunks ++ xs)

inductive Copies : Frame.Family.Scope → String → Pattern → List (Array String × Nat) → List Token → Prop
  | nil : Copies codes path p [] []
  | cons (bind : p.Binds row bound)
      (nested : Expansion (some (p.bind row).2) codes path (bound.push p.marker) body)
      (more : Copies codes path p rest tail) :
      Copies codes path p (row :: rest) (p.block codes row.2 body ++ tail)
end

end ViveProofs.Parser.Layout.Static
