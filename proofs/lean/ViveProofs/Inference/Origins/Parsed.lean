-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Linked

/-! A parsed forwarding argument is a scalar literal, so the resolved call introduces no source variable sites. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Commas Parens Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser.Declarations
open ViveProofs.Effects.Link (Documents)

private theorem atom (h : Literal s e t) : Quiet e := by
  induction h with
  | number => exact number
  | boolean => exact flag
  | wrapped _ _ _ _ ih => exact ih

private theorem bound_arg (arg : Binding Literal s a t) : Quiet a.2 := by
  cases arg with | bound _ _ _ val => exact atom val

private theorem commas (args : Commas (Binding Literal) s xs t) : ∀ a ∈ xs, Quiet a.2 := by
  induction args with
  | stop => simp
  | more _ x _ ih => exact List.forall_mem_cons.mpr ⟨bound_arg x,ih⟩

private theorem arguments_list (args : Parens (Binding Literal) s xs t) : ∀ a ∈ xs, Quiet a.2 := by
  cases args with
  | empty => simp
  | items _ _ args _ =>
    cases args with | first x xs => exact List.forall_mem_cons.mpr ⟨bound_arg x,commas xs⟩

private theorem callable_args (h : Call completeBodies pub pos role s f t) (type_ : f.body = .forwarding tag bs) :
    ∀ x ∈ bs, Quiet x.2 := by
  cases h with
  | redirect _ form =>
    cases form with
    | operation _ _ _ _ tail => rw [tail.2] at type_; cases type_
    | forwarding _ _ _ args _ =>
      cases type_
      exact fun x mem => arguments_list args.1 x (Array.mem_toList.mpr mem)
  | lexical _ _ _ form =>
    cases form with | body _ _ _ _ tail => rw [tail.2] at type_; cases type_
  | value p =>
    have h := p.ordinaryBody
    simp [ViveProofs.Parser.Declarations.Ordinary,type_] at h

private theorem nominal (h : Nominal tag s (.function f) t) : False := by cases h <;> rename_i h <;> cases h

theorem parsed_item (h : Item completeBodies file_ role s d t) : Admissible d := by
  intro f target args val body
  obtain ⟨_,read⟩ := h
  cases read with
  | nominal _ _ packet =>
    simp only [Vive.Surface.Parser.located] at val
    rw [val] at packet
    exact (nominal packet).elim
  | projection _ h => cases h;cases val
  | callable _ _ read =>
    cases DeclValue.function.inj val
    exact callable_args read body
  | implementation _ h => cases h;cases val
  | frame _ h =>
    cases h
    cases DeclValue.function.inj val
    cases body

theorem parsed_aliases (docs : Documents g) : Aliases g := by
  intro u seen d mem
  obtain ⟨_,read⟩ := docs.syntax_ u seen
  obtain ⟨_,_,_,_,_,form⟩ := read.member mem
  exact parsed_item form

end ViveProofs.Inference.Origins
