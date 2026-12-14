-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import ViveProofs.CoreSyntax.Frame.Proper

/-! An authored schema consists of a frame header and its ordered
    clauses, followed by validation of the state layouts. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame clause declare inventory)
open Vive.Source (Line Declaration)
open Header (bind_iff)

inductive Clauses : Frame → List Line → Frame → Prop where
  | done : Clauses f [] f
  | more (h : Clause f line.words g) (tail : Clauses g lines out) : Clauses f (line::lines) out

theorem Clauses.proper (cs : Clauses f lines g) (h : Proper f) : Proper g := by
  induction cs with
  | done => exact h
  | more step _ ih => exact ih (step.proper h)

theorem Clause.base (cs : Clause f ws g) : g.name = f.name ∧ g.origin = f.origin ∧ g.fields = f.fields := by
  cases cs <;> exact ⟨rfl,rfl,rfl⟩

theorem Clauses.base (cs : Clauses f lines g) : g.name = f.name ∧ g.origin = f.origin ∧ g.fields = f.fields := by
  induction cs with
  | done => exact ⟨rfl,rfl,rfl⟩
  | more step _ ih => exact ⟨ih.1.trans step.base.1,ih.2.1.trans step.base.2.1,ih.2.2.trans step.base.2.2⟩

def Body (path name : String) (spec : List String) (lines : List Line) (f : Frame) :=
  ∃ initial, Start path name spec initial ∧ Clauses initial lines f ∧ Distinct f

theorem Body.ready (b : Body path name spec lines f) : Ready f := by
  obtain ⟨_,s,c,ok⟩ := b
  exact ⟨c.proper s.proper,ok⟩

theorem Body.header (b : Body path name spec lines f) :
    f.name = name ∧ f.origin = path ∧ Layouts.Matches Spells spec f.fields := by
  obtain ⟨_,⟨_,spells,_,_,_,rfl⟩,c,_⟩ := b
  obtain ⟨n,p,fields⟩ := c.base
  exact ⟨n,p,by rw [fields]; exact spells⟩

/-- The layout before module binding assigns its lookup key. -/
abbrev lexicalFrame (f : Frame) := {f with key := f.name}

private theorem Clause.key (cs : Clause f ws g) : g.key = f.key := by
  cases cs <;> rfl

theorem Clauses.key (h : Clauses f lines g) : g.key = f.key := by
  induction h with
  | done => rfl
  | more step _ ih => exact ih.trans step.key

theorem Body.lexicalFrame (h : Body path name spec lines f) : lexicalFrame f = f := by
  obtain ⟨_,⟨_,_,_,_,_,rfl⟩,cs,_⟩ := h
  have same : f.name = f.key := cs.base.1.trans cs.key.symm
  exact congrArg (fun n => {f with key := n}) same

def Declared (path : String) (d : Declaration) (f : Frame) :=
  ∃ spec, d.words = "frame" :: f.key :: spec ∧ !d.isPrivate ∧
    Body path (d.sourceName?.getD f.key) spec d.body.toList (lexicalFrame f)

theorem Declared.ready (h : Declared path d f) : Ready f := by
  obtain ⟨_,_,_,b⟩ := h
  obtain ⟨⟨n,live,unique,fs,ex,word,states,names,active⟩,layouts⟩ := b.ready
  exact ⟨⟨n,live,unique,fs,ex,word,states,names,active⟩,layouts⟩

theorem Declared.origin (h : Declared path d f) : f.origin = path := by
  obtain ⟨_,_,_,b⟩ := h
  exact b.header.2.1

private theorem located (x : Except String α) : x.mapError e = .ok t ↔ x = .ok t := by
  cases x <;> simp [Except.mapError]

private def read (fields : List Vive.SourceSlots.Field) (f : Frame) (line : Line) :=
  (clause f line.words (inventory fields)).mapError fun e => s!"{line.location}: {e}"

private theorem clauses_iff : (lines : List Line).foldlM (read f.fields) f = .ok g ↔ Clauses f lines g := by
  induction lines generalizing f with
  | nil =>
    constructor <;> intro ok <;> cases ok
    · exact .done
    · rfl
  | cons h t ih =>
    simp only [List.foldlM_cons,bind_iff,read,located,clause_iff]
    constructor
    · rintro ⟨q,head,tail⟩
      rw [←head.base.2.2,ih] at tail
      exact .more head tail
    · intro run
      cases run with
      | more head tail =>
        refine ⟨_,head,?_⟩
        rw [←head.base.2.2,ih]
        exact tail

private theorem check_iff : (∃ u, (f : Frame).checkLayouts = .ok u) ↔ Distinct f := by
  constructor
  · rintro ⟨_,ok⟩; exact (Frame.checkLayouts_ok_iff f).mp ok
  · intro ok; exact ⟨(),(Frame.checkLayouts_ok_iff f).mpr ok⟩

def IsFrame (d : Declaration) := d.words.head? = some "frame"
def Fresh (n : String) (prior : List Frame) := n ∉ prior.map Frame.key

open Vive.Frontend.Layouts (Registry)

def Item (path : String) (prior : Registry) (d : Declaration) (out : Registry) :=
  (¬IsFrame d ∧ out = prior) ∨ ∃ f, Declared path d f ∧ Fresh f.key prior.rev ∧ out = prior.push f

private theorem named (form : d.words = "frame"::n::fs) :
    Vive.Frontend.Layouts.schema path prior d = .ok out ↔
      Fresh n prior.rev ∧ !d.isPrivate ∧ ∃ f, Body path (d.sourceName?.getD n) fs d.body.toList f ∧
        out = prior.push {f with key := n} := by
  simp only [Vive.Frontend.Layouts.schema,form]
  have exists_ : prior.rev.any (fun f : Frame => f.key == n) = false ↔ Fresh n prior.rev := by
    simp [Fresh]
  rw [prior.present,←exists_]
  cases prior.rev.any (fun f => f.key == n) <;> cases d.isPrivate <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,Bool.not_true,Bool.not_false,if_false,if_true,pure_bind,
      true_and,false_and,Line.problem,reduceCtorEq] <;> try {exact iff_false_intro (by intro h; cases h)}
  simp only [inventory_eq,bind_iff,located,declare_iff,pure,Except.pure,Except.ok.injEq]
  change (∃ g, Start path (d.sourceName?.getD n) fs g ∧ ∃ f, d.body.foldlM (read g.fields) g = .ok f ∧ ∃ u, f.checkLayouts = .ok u ∧ prior.push {f with key := n} = out) ↔ _
  simp only [←Array.foldlM_toList,clauses_iff]
  constructor
  · rintro ⟨g,start,f,cs,u,check,eq⟩
    exact ⟨f,⟨_,start,cs,check_iff.mp ⟨u,check⟩⟩,eq.symm⟩
  · rintro ⟨f,⟨g,start,cs,check⟩,eq⟩
    obtain ⟨u,ok⟩ := check_iff.mpr check
    exact ⟨g,start,f,cs,u,ok,eq.symm⟩

theorem schema_iff : Vive.Frontend.Layouts.schema path prior d = .ok out ↔ Item path prior d out := by
  by_cases frame : IsFrame d
  · obtain ⟨rest,form⟩ := List.head?_eq_some_iff.mp frame
    cases rest with
    | nil => simp [Vive.Frontend.Layouts.schema,form,Line.problem,Item,frame,Declared]
    | cons n fs =>
      rw [named form]
      simp only [Item,frame,not_true_eq_false,false_and,false_or]
      constructor
      · rintro ⟨fresh,visible,f,body,assign⟩
        refine ⟨{f with key := n},⟨fs,form,visible,?_⟩,fresh,assign⟩
        change Body path (d.sourceName?.getD n) fs d.body.toList (lexicalFrame f)
        rw [body.lexicalFrame]
        exact body
      · rintro ⟨f,⟨spec,eq,visible,body⟩,fresh,assign⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj (List.cons.inj (form.symm.trans eq)).2
        exact ⟨fresh,visible,lexicalFrame f,body,assign⟩
  · have no (f) : ¬Declared path d f := by
      rintro ⟨_,eq,_⟩; apply frame; simp [IsFrame,eq]
    simp only [Item,frame,not_false_eq_true,true_and,no,false_and,exists_false,or_false]
    unfold Vive.Frontend.Layouts.schema
    split <;> simp_all [IsFrame,pure,Except.pure,eq_comm]

end ViveProofs.CoreSyntax.Schemas

