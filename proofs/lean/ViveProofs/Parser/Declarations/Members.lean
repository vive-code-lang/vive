-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import ViveProofs.Parser.Declarations.Claims
import ViveProofs.Parser.Declarations.Lists

/-! Braced member lists. Records concatenate their semicolon-terminated
fields. Variants use a comma between alternatives and may finish with one.
Both readers preserve member order and require pairwise distinct names. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Parse Token accept peek expect)
open Vive.Surface.Parser (members)
open scoped Vive.Surface.Pass.Recursion
variable {α β : Type}

inductive Join : Bool → Cursor → Cursor → Prop
  | bare : Join false s s
  | comma (mark : (token s).text = ",") : Join true s (advance s)

inductive Interior (r : Cursor → α → Cursor → Prop) (commas : Bool) :
    Cursor → List α → Cursor → Prop
  | finish (cl : (token s).text = "}") : Interior r commas s [] s
  | last (use_ : commas = true) (open_ : (token s).text ≠ "}")
      (item : r s x t) (final_ : (token t).text ≠ ",") : Interior r commas s [x] t
  | next (open_ : (token s).text ≠ "}") (item : r s x u) (join : Join commas u v)
      (rest : Interior r commas v xs t) : Interior r commas s (x :: xs) t

inductive Members (r : Cursor → α → Cursor → Prop) (expand : Array α → Array (Token × β))
    (commas : Bool) (s : Cursor) (xs : List (Token × β)) : Cursor → Prop
  | braced (op : (token s).text = "{") (items : Interior r commas (advance s) rows.toList t)
      (ordered : (expand rows).toList = xs) (unique_ : (keys xs).Nodup)
      (cl : (token t).text = "}") : Members r expand commas s xs (advance t)

private def step (commas : Bool) (p : Parse α) (a : Array α) :
    Parse (ForInStep (Array α)) := do
  if (← peek).text != "}" then
    let b := a.push (← p)
    if commas then
      unless ← accept "," do return .done b
    return .yield b
  return .done a

variable {p : Parse α} {r : Cursor → α → Cursor → Prop}

private theorem member_done (ok : ∀ s x t, Reads p s x t ↔ r s x t) :
    Reads (step c p a) s (.done b) t ↔
    ((token s).text = "}" ∧ a = b ∧ s = t) ∨
    (c = true ∧ (token s).text ≠ "}" ∧ ∃ x, r s x t ∧ (token t).text ≠ "," ∧ a.push x = b) := by
  cases c <;> by_cases e : (token s).text = "}" <;> simp [step,e,ok,and_assoc,and_comm,and_left_comm,exists_and_left]
  constructor
  · rintro ⟨x,_,read,rfl,add,stop⟩; exact ⟨x,read,add,stop⟩
  · rintro ⟨x,read,add,stop⟩; exact ⟨x,t,read,rfl,add,stop⟩

private theorem member_more (ok : ∀ s x t, Reads p s x t ↔ r s x t) :
    Reads (step c p a) s (.yield b) t ↔
    (token s).text ≠ "}" ∧ ∃ x u, r s x u ∧ Join c u t ∧ a.push x = b := by
  have bare (u t) : Join false u t ↔ u = t := ⟨fun j => by cases j; rfl, fun e => e ▸ .bare⟩
  have comma (u t) : Join true u t ↔ (token u).text = "," ∧ advance u = t :=
    ⟨fun j => by cases j; exact ⟨by assumption,rfl⟩, fun ⟨c,e⟩ => e ▸ .comma c⟩
  cases c <;> by_cases e : (token s).text = "}" <;> simp [step,e,ok,bare,comma,and_assoc,and_comm,and_left_comm,exists_and_left]
  constructor
  · rintro ⟨x,read,add⟩; exact ⟨x,t,read,rfl,add⟩
  · rintro ⟨x,_,read,rfl,add⟩; exact ⟨x,read,add⟩

private theorem of_steps (ok : ∀ s x t, Reads p s x t ↔ r s x t)
    (steps : Steps (fun a => Reads (step c p a)) a s b t) :
    ∃ ys, Interior r c s ys t ∧ b.toList = a.toList ++ ys := by
  induction steps with
  | done stop =>
    rcases (member_done ok).mp stop with ⟨cl,rfl,rfl⟩ | ⟨commas,op,x,item,end_,rfl⟩
    · exact ⟨[],.finish cl,by simp⟩
    · exact ⟨[x],.last commas op item end_,by simp⟩
  | more next _ ih =>
    obtain ⟨op,x,u,item,sep,rfl⟩ := (member_more ok).mp next
    obtain ⟨ys,rest,arr⟩ := ih
    exact ⟨x :: ys,.next op item sep rest,by simpa using arr⟩

private theorem Interior.steps (ok : ∀ s x t, Reads p s x t ↔ r s x t) (h : Interior r c s ys t)
    (arr : b.toList = a.toList ++ ys) : Steps (fun a => Reads (step c p a)) a s b t := by
  induction h generalizing a with
  | finish cl => exact .done ((member_done ok).mpr (.inl ⟨cl,by simpa using arr.symm,rfl⟩))
  | last commas op item last =>
    exact .done ((member_done ok).mpr (.inr ⟨commas,op,_,item,last,Array.ext' (by simpa using arr.symm)⟩))
  | @next s x u v ys t op item sep rest ih =>
    exact .more ((member_more ok).mpr ⟨op,x,u,item,sep,rfl⟩) (ih (by simpa using arr))

theorem members_iff {xs : Array (Token × β)} (ok : ∀ s x t, Reads p s x t ↔ r s x t) :
    Reads (members c p expand message) s xs t ↔ Members r expand c s xs.toList t := by
  change Reads (expect "{" >>= fun _ => forIn Lean.Loop.mk #[] (fun _ => step c p) >>= fun rows =>
    expect "}" >>= fun _ => (discard <| Vive.Surface.Parser.claimBy {} (expand rows) Prod.fst message) >>=
      fun _ => pure (expand rows)) s xs t ↔ _
  simp [forIn_iff,claimBy_iff,and_assoc,exists_and_left,empty_claims]
  constructor
  · rintro ⟨op,rows,u,steps,cl,unique_,rfl,rfl⟩
    obtain ⟨ys,body,arr⟩ := of_steps ok steps
    have e : rows.toList = ys := arr
    exact .braced op (e.symm ▸ body) rfl unique_ cl
  · rintro ⟨op,body,ordered,unique_,cl⟩
    exact ⟨op,_,_,body.steps ok rfl,cl,by simpa [ordered,keys] using unique_,rfl,Array.ext' ordered⟩

theorem Interior.span (h : Interior r c s xs t) (move : Advancing r) : Span s t := by
  induction h with
  | finish => exact .refl
  | last _ _ item => exact move item
  | next _ item join _ ih =>
    cases join with
    | bare => exact (move item).trans ih
    | comma => exact ((move item).trans .advance).trans ih

theorem Members.span (h : Members r expand c s xs t) (move : Advancing r) : Span s t := by
  obtain ⟨_,body,_,_,_⟩ := h
  exact (Span.advance.trans (body.span move)).trans .advance

open Grammar (Rule)
open Grammar.Rule (literal many optional)
local infixr:60 " ⋅ " => Rule.seq

theorem Interior.fields (h : Interior r false s xs t)
    (move : Advancing r) (ok : Expresses r g shape) (plain : PlainNames s) :
    Syntax g (many shape) s t := by
  induction h with
  | finish => exact .none
  | last use_ => cases use_
  | next _ item join _ ih =>
    cases join
    exact (ok item plain).more (ih (plain.span (move item)))

private theorem Interior.chain (h : Interior r true s xs t)
    (move : Advancing r) (ok : Expresses r g shape) (plain : PlainNames s) (nonempty : xs ≠ []) :
    ∃ u v, Syntax g shape s u ∧ Syntax g (many (literal "," ⋅ shape)) u v ∧
      Syntax g (optional (literal ",")) v t := by
  induction h with
  | finish => exact (nonempty rfl).elim
  | last _ _ item => exact ⟨_,_,ok item plain,.none,.absent⟩
  | @next s x u v xs t _ item join rest ih =>
    cases join with
    | comma mark =>
      by_cases emp : xs = []
      · subst xs; cases rest
        exact ⟨_,_,ok item plain,.none,(Syntax.literal mark).present⟩
      · obtain ⟨_,_,y,ys,end_⟩ := ih (plain.span (move item)).advance emp
        exact ⟨_,_,ok item plain,((Syntax.literal mark).seq y).more ys,end_⟩

def variantList (shape : Rule) := shape ⋅ many (literal "," ⋅ shape) ⋅ optional (literal ",")

theorem Interior.variants (h : Interior r true s xs t)
    (move : Advancing r) (ok : Expresses r g shape) (plain : PlainNames s) (nonempty : xs ≠ []) :
    Syntax g (variantList shape) s t := by
  obtain ⟨_,_,item,rest,comma⟩ := h.chain move ok plain nonempty
  exact item.seq (rest.seq comma)

end ViveProofs.Parser.Declarations
