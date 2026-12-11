-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies
import ViveProofs.CoreSyntax.File.Reader

/-! File rows handled directly by the Core declaration reader. A
    physical document uses one row transition per authored line. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Cursor Row)
open Bodies (Context State)
open Header (bind_iff)

def Local (ctx : Context) (r : Row) := ∀ c, Bodies.directive ctx.headers ctx.interfaces r c ctx.surfaceNotes = none

theorem requirePlain_iff (ctx : Context) (first stop : Nat) :
    ctx.requirePlain first stop = .ok () ↔
      ∀ n, first ≤ n → n ≤ stop → (h : n-1 < ctx.sites.size) → ctx.sites[n-1].fragment = none := by
  rw [Context.requirePlain]
  split
  next live =>
    cases site : ctx.sites[first-1].fragment with
    | some val =>
      simp only [site,Option.isSome_some,↓reduceIte,Vive.Surface.failAt,reduceCtorEq,false_iff]
      intro h
      have := h first (by omega) live.1 live.2
      simp [site] at this
    | none =>
      simp only [site,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      rw [requirePlain_iff ctx (first+1) stop]
      constructor
      · intro rows n lo hi at_
        by_cases same : n = first
        · subst n; exact site
        · exact rows n (by omega) hi at_
      · exact fun rows n lo hi at_ => rows n (by omega) hi at_
  next done =>
    constructor
    · intro _ n lo hi at_; omega
    · intros; rfl
termination_by stop+1-first

def Plain (ctx : Context) (rows : List Row) :=
  ∀ r ∈ rows, Local ctx r ∧ ctx.requirePlain r.number r.number = .ok ()

def Block (ctx : Context) (row : Row) (s t : Blocks.State) := s.read ctx.calls.nominals ctx.file row = .ok t

private def Lift (ctx : Context) (r : Row) (s t : State) := ∃ b, Block ctx r s.blocks b ∧ t = {s with blocks := b}

private theorem step_iff (h : Local ctx r ∧ ctx.requirePlain r.number r.number = .ok ()) : ctx.step r i = .ok (j,k) ↔ Lift ctx r i j ∧ k = {} := by
  simp only [Context.step,h.1 i.blocks.current,h.2,bind_iff,exists_const,true_and,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,done,rfl,rfl⟩; exact ⟨⟨_,done,rfl⟩,rfl⟩
  · rintro ⟨⟨_,done,rfl⟩,rfl⟩; exact ⟨_,done,rfl,rfl⟩

private theorem lifted {s t : State} :
    Read (Lift ctx) rows s t ↔ ∃ b, Read (Block ctx) rows s.blocks b ∧ t = {s with blocks := b} := by
  induction rows generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨_,.done,rfl⟩
    · rintro ⟨_,same,rfl⟩; cases same; exact .done
  | cons r rows ih =>
    constructor
    · intro h; cases h with
      | more step rest =>
        obtain ⟨b,done,rfl⟩ := step
        obtain ⟨u,tail,last⟩ := ih.mp rest
        exact ⟨u,.more done tail,last⟩
    · rintro ⟨_,h,last⟩
      cases h with
      | @more _ _ b _ _ step rest =>
        refine .more (b := {s with blocks := b}) ⟨_,step,rfl⟩ ?_
        exact ih.mpr ⟨_,rest,last⟩

theorem finished_iff : (b : Blocks.State).finished = .ok m ↔ b.current = none ∧ b.result = m := by
  cases h : b.current <;> simp [Blocks.State.finished,h,Line.problem,pure,Except.pure,bind,Except.bind]

private theorem finish_iff (ctx : Context) (blocks : Blocks.State) :
    ctx.finish {blocks} = .ok (m,embedded) ↔ blocks.current = none ∧ blocks.result = m ∧ embedded = {} := by
  simp only [Context.finish,bind_iff,finished_iff]
  cases ctx.retain <;> simp [pure,Except.pure,bind,Except.bind,eq_comm,and_assoc]

def initial (file : Option String) (shapes : Vive.Surface.Frame.RecordShapes) : Blocks.State :=
  {result := {file},shapes}

theorem read_iff (input : Document text rows stop) (plain : Plain ctx rows) :
    ctx.read text shapes = .ok (m,embedded) ↔ ∃ b, Read (Block ctx) rows (initial ctx.file shapes) b ∧
      b.current = none ∧ b.result = m ∧ embedded = {} := by
  have run {s t} : Rows.foldM text ctx.step {} s = .ok t ↔
      ∃ b, Read (Block ctx) rows s.blocks b ∧ t = {s with blocks := b} :=
    (input.trace.fold_iff (fun r m _ _ _ => step_iff (plain r m))).trans lifted
  rw [Context.read,bind_iff]
  simp only [run]
  constructor
  · rintro ⟨_,⟨_,read,rfl⟩,end_⟩
    exact ⟨_,read,(finish_iff ..).mp end_⟩
  · rintro ⟨b,read,finish⟩
    exact ⟨{blocks := b},⟨_,read,rfl⟩,(finish_iff ..).mpr finish⟩

end ViveProofs.CoreSyntax.File
