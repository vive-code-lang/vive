-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Readers
import ViveProofs.Parser.Layout.Retained.Choose
import ViveProofs.Compiler.Catalog

/-! A successful read with logical exits selects a retained logical
    definition. Window selection can redirect the lookup to an
    original worker and attach a projection to its source. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Surface.Frame.Logical (privateTokens)
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)

def Logical (s : Frame.Source) := s.body.logical.isSome = true

/-- An embedded frame was retained by the Core source loader. Its
    enclosing lexical declaration is the one associated with its
    exact scanned tokens in the block inventory. -/
def Embedded (snap : Vive.Surface.Package.FramedText) (file proc : String) (s : Frame.Source) :=
  ∃ env unit blocks, Vive.Source.embeddedBodies snap.text file env = .ok (unit,blocks) ∧
    ∃ d ts shapes, (d,ts,shapes) ∈ blocks.frames.toList ∧
      ∃ owner sig, Vive.Core.declaredProc d.procedure.get!.name = .ok sig ∧
        owner.declaration = d ∧ owner.body = {tokens := privateTokens snap.sites ts} ∧ owner.enclosing = none ∧
        Related file proc sig.name owner (bare s)

theorem Embedded.physical (source : Embedded snap file proc s) : s.body.logical = none := by
  obtain ⟨_,_,_,_,_,_,_,_,parent,_,_,_,body,_,related⟩ := source
  have same : s.body = parent.body := related.body
  rw [same,body]

theorem Embedded.source (source : Embedded snap file proc s) :
    ∃ env unit blocks d ts shapes, Vive.Source.embeddedBodies snap.text file env = .ok (unit,blocks) ∧
      (d,ts,shapes) ∈ blocks.frames.toList ∧ s.body.tokens = privateTokens snap.sites ts ∧
      (s.enclosing.map Prod.fst).getD s.declaration = d := by
  obtain ⟨env,unit,blocks,r,d,ts,shapes,mem,owner,_,_,same,body,root,related⟩ := source
  have tokens : s.body = owner.body := related.body
  exact ⟨env,unit,blocks,d,ts,shapes,r,mem,by rw [tokens,body],(related.parent root).trans same⟩

theorem direct_origin (ok : directSource (LogicalSource.prepare schemas env file snap) target resolve = .ok (some (.framed s))) :
    Captured snap file target.name (Vive.Surface.Frame.Logical.CodeScope.forHeader env.codes snap.names.types) resolve s ∨ Embedded snap file target.name s := by
  unfold directSource at ok
  obtain ⟨item,hit,ok⟩ := bind_ok ok
  cases item with
  | some a =>
    cases ok
    obtain ⟨_,eq,origin⟩ := lookup hit
    cases eq
    exact .inl origin
  | none =>
    dsimp only at ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨⟨unit,blocks⟩,retained,ok⟩ := bind_ok ok
      dsimp only at ok
      obtain ⟨found,selected,ok⟩ := bind_ok ok
      split at ok
      · cases ok
        obtain ⟨sig,raw,parent,mem,made,rel⟩ := choose_origin selected
        simp only [Array.toList_map,List.mem_map] at mem
        obtain ⟨⟨d,ts,shapes⟩,mem,read⟩ := mem
        obtain ⟨_,decl,hit⟩ := bind_ok read
        cases hit
        have k := bound made
        refine .inr ⟨_,unit,blocks,retained,d,ts,shapes,mem,parent,sig,decl,k.decl,k.body,k.enclosing,?_⟩
        rw [bare_self (rel.clean k.slice)]
        exact rel
      · obtain ⟨_,_,ok⟩ := bind_ok ok
        split at ok
        · cases ok
        · obtain ⟨_,_,ok⟩ := bind_ok ok
          obtain ⟨bodies,_,ok⟩ := bind_ok ok
          split at ok
          · simp [pure,Except.pure] at ok
          · cases ok
    · cases ok

theorem direct (ok : directSource (LogicalSource.prepare schemas env file snap) target resolve = .ok (some (.framed s)))
    (logical : Logical s) : Captured snap file target.name (Vive.Surface.Frame.Logical.CodeScope.forHeader env.codes snap.names.types) resolve s := by
  rcases direct_origin ok with source | embedded
  · exact source
  · simp [Logical,embedded.physical] at logical

def Requested (key : String) (s : Frame.Source) (proc : String) :=
  proc = key ∨ ∃ b d, s.slice? = some b ∧ b.original? = some d ∧ d.name = proc

/-- The slice lowering can produce a worker with no lexical original.
    Its catalog entry contains the projection and an empty body. -/
def Synthetic (s : Frame.Source) :=
  ∃ b : Slices.Projection, b.original? = none ∧
    s = {signature := default,body := {tokens := #[]},slice? := some b,params := b.worker.params}

theorem Synthetic.physical (h : Synthetic s) : s.body.logical = none := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

theorem projection_origin {fetch : Vive.Core.Proc → SourceLookup → Result (Option Authored)}
    (ok : withProjection index q fetch = .ok (some (.framed s))) :
    Synthetic s ∨ ∃ proc lookup worker, Requested q.decl.name s proc.name ∧ bare worker = bare s ∧
      lookup.origin = q.decl.origin ∧ fetch proc lookup = .ok (some (.framed worker)) := by
  unfold withProjection at ok
  split at ok
  · rename_i b has
    split at ok
    · rename_i original backed
      obtain ⟨item,hit,ok⟩ := bind_ok ok
      split at ok
      · rename_i worker
        cases ok
        exact .inr ⟨_,_,worker,.inr ⟨b,original,rfl,backed,rfl⟩,rfl,rfl,hit⟩
      · cases ok
      · cases ok
    · rename_i absent
      cases ok
      have empty : b.original? = none := by
        cases eq : b.original? with
        | none => rfl
        | some p => exact (absent p eq).elim
      exact .inl ⟨b,empty,rfl⟩
  · exact .inr ⟨_,_,s,.inl rfl,rfl,rfl,ok⟩

end ViveProofs.Parser.Layout.Retained
