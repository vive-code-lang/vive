-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Reader

/-! The stream keeps its final marker. Each selected row contributes
    exactly one block, in the same order as the selected values. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface

theorem Walk.ending (h : Walk pending codes path ts i levels xs) : ∃ ys, xs = ys ++ [ts.back!] := by
  refine Walk.rec (motive_1:=fun _ _ _ _ _ _ => True) (motive_3:=fun _ _ _ _ _ _ => True)
    (motive_2:=fun _ _ _ ts _ _ xs _ => ∃ ys, xs = ys ++ [ts.back!]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; trivial
  · intros; trivial
  · intros; exact ⟨[],rfl⟩
  · intro i ts _ levels _ _ row xs _ _ _ _ _ ih
    obtain ⟨ys,rfl⟩ := ih
    exact ⟨row.toList ++ ys, by simp⟩
  · intros; assumption
  · intros; assumption
  · intro _ _ ts i f first body _ levels chunks xs _ _ _ _ _ ih
    obtain ⟨ys,rfl⟩ := ih
    exact ⟨chunks ++ ys,by simp⟩
  · intros; trivial
  · intros; trivial

theorem Walk.nonempty (h : Walk pending codes path ts i levels xs) : xs ≠ [] := by
  obtain ⟨ys,rfl⟩ := h.ending
  simp

theorem Expansion.terminal (h : Expansion pending codes path ts out) : out.back? = ts.back? := by
  cases h with
  | raw => exact (boundInputs_bounds pending codes ts).2
  | run active trace =>
    let input := (Frame.Logical.Static.boundInputs pending codes ts).2
    apply Eq.trans _ (boundInputs_bounds pending codes ts).2
    obtain ⟨t,mem,_⟩ := active
    obtain ⟨j,live,_⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
    have last : input.size-1 < input.size := by dsimp only [input]; omega
    obtain ⟨ys,eq⟩ := trace.ending
    have marker : out.toList.getLast? = some input.back! := by rw [eq]; simp [input]
    change out.back? = input.back?
    simpa [Array.back?,Array.back!,getElem!_pos input (input.size-1) last,last] using marker

def Instance (codes : Frame.Family.Scope) (path : String) (p : Pattern) (row : Array String × Nat) (body : Array Token) :=
  ∃ bound, p.Binds row bound ∧ Expansion (some (p.bind row).2) codes path (bound.push p.marker) body

def Ordered (codes : Frame.Family.Scope) (path : String) (p : Pattern) (rows : List (Array String × Nat)) (xs : List Token) :=
  ∃ blocks : List ((Array String × Nat) × Array Token), blocks.map Prod.fst = rows ∧
    xs = blocks.flatMap (fun b => p.block codes b.1.2 b.2) ∧ ∀ b ∈ blocks, Instance codes path p b.1 b.2

theorem Copies.blocks (h : Copies codes path p rows xs) : Ordered codes path p rows xs := by
  induction rows generalizing xs with
  | nil => cases h; exact ⟨[],rfl,rfl,by simp⟩
  | cons row rest ih =>
    cases h with
    | @cons _ _ body _ _ _ _ _ bound nested more =>
      obtain ⟨done,names,laid,items⟩ := ih more
      exact ⟨(row,body)::done,by simp [names],by simp [laid],List.forall_mem_cons.mpr ⟨⟨_,bound,nested⟩,items⟩⟩

/-- A local binding copies its suffix exactly once, with the selected
    literal, word or member and no additional indentation shift. -/
theorem Selected.binding (s : Selected codes path ts i (.family f) first body) (local_ : Frame.FamilyDirective.operation ts i = "let") :
    let view := Frame.Logical.selectorView ts i
    ∃ key t text stop, BindingPrefix path view.tokens view.start key t ∧
      Initializer codes.constants path (view.tokens.extract t.pos stop) view.tokens[view.start]!.toSite text ∧
      first = stop+view.offset ∧
      f = {names := #[key], rows := #[#[text]]} ∧
      Interval ts (bindingColumn codes ts i first) first body.stop ∧ body.shift = 0 := by
  have h := s.header
  rw [Header,if_pos local_] at h
  obtain ⟨_,_,_,⟨_,bind,_,value⟩,eq,end_⟩ := h.2
  refine ⟨_,_,_,_,bind,value,end_,Frame.Logical.Static.Directive.family.inj eq,?_⟩
  simpa [Extent,local_] using s.interval

theorem Selected.width (s : Selected codes path ts i (.family f) first body) (mem : row ∈ f.rows.toList) :
    row.size = f.names.size := by
  by_cases local_ : Frame.FamilyDirective.operation ts i = "let"
  · obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := s.binding local_
    simp_all
  obtain ⟨_,h,_⟩ := s.header.family local_
  exact h.width mem

end ViveProofs.Parser.Layout.Static
