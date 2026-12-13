-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Written
import ViveProofs.Text.Prefix
import ViveProofs.Text.Suffix
import ViveProofs.CoreSyntax.Ebnf.Slots
import ViveProofs.CoreSyntax.Ebnf.Nominal.Shapes
import ViveProofs.CoreSyntax.Physical.Nominal.Header
import ViveProofs.CoreSyntax.Physical.Nominal.Attributes
import ViveProofs.CoreSyntax.Physical.Nominal.Fields

/-! Declaration names, typed slots and primitive attributes
    occupy whole physical words in the storage grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar (Supplies)
open Grammar.Rule (ref many)
open Physical.Nominal (NameForm Slots)

structure Rules (g : Grammar.Rules) : Prop where
  forms : Supplies g shapes
  fields : Supplies g slots
  types : Supplies g constructors
  nums : Numbers g

open Vive.Source (memberName)
open Grammar

private theorem delimited (xs : List Char) (ok : ∀ c ∈ xs, c ≠ '\n' ∧ c ≠ '`' ∧ c ≠ '\\') :
    Lexer.ThroughQuote '`' (xs ++ ['`']) := by
  induction xs with
  | nil => exact .close
  | cons c cs ih =>
    obtain ⟨a,b,d⟩ := ok c (.head cs)
    exact .plain a b d (ih (fun x member => ok x (.tail c member)))

private theorem spelled (n : Lexical.Name (memberName w) true) : Lexical.PhysicalName w := by
  unfold memberName at n
  split at n
  · rename_i yes
    obtain ⟨start,stop⟩ := Bool.and_eq_true_iff.mp yes
    let tail := w.drop 1
    have head : w.toList = '`' :: tail.toList := by
      obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp ((Text.front_iff w _ (by decide)).mp start)
      change w.data = '`' :: (w.drop 1).data
      change w.data = '`' :: xs at eq
      rw [Text.drop_eq,eq]; rfl
    refine .inr ⟨_,head,?_⟩
    rw [(Text.endsWith_dropRight tail "`").mp stop]
    apply delimited
    intro c member
    have banned (a : Char) (bad : ¬ Lexical.Subsequent a true) : c ≠ a :=
      fun eq => n.excludes bad (eq ▸ member)
    refine ⟨banned _ ?_,banned _ ?_,banned _ ?_⟩ <;> unfold Lexical.Subsequent Lexical.Initial <;> decide
  · exact .inl n

theorem memberWord (n : Header.Name (memberName w)) : Written g (.token "CORE-NAME") [w] :=
  Written.one (.token ((Lexical.physical_iff w).mpr (spelled n)))

theorem declared (h : NameForm raw n params) : Written g generic [raw] :=
  Written.generic (.inr ⟨_,h.1⟩)

theorem concrete (h : NameForm raw n []) : Written g symbol [raw] := by
  obtain ⟨⟨_,args,ps,app,all,roles⟩,valid,_⟩ := h
  have none : ps = [] := List.map_eq_nil_iff.mp roles.1.symm
  subst ps
  cases all
  rcases app.spelling with text | ⟨_,_,_,bad,_⟩
  · apply Written.small
    rw [text]
    exact Packed.symbol valid
  · contradiction

namespace Rules

theorem typ (r : Rules g) (h : Types.Denotes scope ps word ty) : Written g storageType [word] := by
  obtain ⟨_,parsed,_⟩ := h
  exact Written.small (source_type r.types r.nums parsed)

theorem slot (r : Rules g) (h : Resolved.TypedSlot scope params loc word s) : Written g typed [word] :=
  Written.small (typed_slot r.fields r.types r.nums scope ((Resolved.slot_iff _).mpr h))

theorem payload (r : Rules g) (h : Slots scope params loc ws ss) : Written g (many typed) ws :=
  Written.many (fun _ m => let ⟨_,_,it⟩ := h.left m; r.slot it)

end Rules
end ViveProofs.CoreSyntax.Ebnf.Nominal
