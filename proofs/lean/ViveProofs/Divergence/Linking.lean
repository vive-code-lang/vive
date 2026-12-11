-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence.Serial
import Vive.Compiler.Correspondence.Link

/-! Relinking a selected worker preserves infinite serial execution.
    Each instruction moves the two machines together, with the same
    memory and provider state in every saved and active frame. -/
namespace ViveProofs.Divergence
open Vive.Core Reference
open Vive.Compiler.Correspondence

private inductive Linked (rename : Link.Renaming) (names : List String) (mode : Bool) : Configuration σ → Configuration σ → Prop
  | pair (frames : Link.Frames rename names f g mode) (stack : Link.Saves rename names ks ls mode) :
      Linked rename names mode ⟨f,ks,m,s⟩ ⟨g,ls,m,s⟩

variable {σ : Type} {oracle : Provider.Oracle σ} {policy : RunPolicy} {p q : Checked}

private theorem left (ok : Link.Valid p q rename names mode) (pair : Linked rename names mode x y)
    (step : Continues p policy oracle x z) : ∃ b, Continues q policy oracle y b ∧ Linked rename names mode z b := by
  cases pair with
  | pair f ks =>
    obtain ⟨_,other,moved⟩ := Link.provider_step ok f ks step
    cases moved with
    | next f ks => exact ⟨⟨_,_,_,_⟩,other,.pair f ks⟩

private theorem right (ok : Link.Valid p q rename names mode) (pair : Linked rename names mode x y)
    (step : Continues q policy oracle y z) : ∃ a, Continues p policy oracle x a ∧ Linked rename names mode a z := by
  cases pair with
  | pair f ks =>
    obtain ⟨_,other,moved⟩ := Link.provider_back ok f ks step
    cases moved with
    | next f ks => exact ⟨⟨_,_,_,_⟩,other,.pair f ks⟩

private theorem transport {R : Configuration σ → Configuration σ → Prop}
    (move : ∀ {a b c}, R a b → Continues p policy oracle a c → ∃ d, Continues q policy oracle b d ∧ R c d)
    (start : R x y) (inf : Diverges p policy oracle x) : Diverges q policy oracle y := by
  apply Diverges.coinduct (live := fun w => ∃ v, R v w ∧ Diverges p policy oracle v) ⟨_,start,inf⟩
  rintro b ⟨a,rel,src⟩
  obtain ⟨c,step,tail⟩ := src.tail
  obtain ⟨d,go,known⟩ := move rel step
  exact ⟨d,go,c,known,tail⟩

theorem linked_iff (c : Link.Certificate p q rename root mode)
    (one : p.findProc? root = some a) (two : q.findProc? (rename root) = some b) :
    Diverges p policy oracle ⟨Machine.frame a args,[],m,h⟩ ↔ Diverges q policy oracle ⟨Machine.frame b args,[],m,h⟩ := by
  obtain ⟨_,_,src,dst,same⟩ := c.valid.pair c.contains
  cases Option.some.inj (one.symm.trans src)
  cases Option.some.inj (two.symm.trans dst)
  have pair : Linked rename c.names mode ⟨Machine.frame a args,[],m,h⟩ ⟨Machine.frame b args,[],m,h⟩ := by
    unfold Machine.frame
    rw [Link.entrySlots_eq same.2.2.2.1]
    exact .pair (.here same) .empty
  exact ⟨transport (left c.valid) pair, transport (R := fun a b => Linked rename c.names mode b a) (right c.valid) pair⟩

end ViveProofs.Divergence
