-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Lists
import ViveProofs.Parser.Syntax

/-! A module reader visits declarations in order. Each step can publish
a value declaration, update the place unit, or do both. The returned
array consists of exactly the published entries in source order. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor Parse peek)
open Vive.Surface.Parser (collect)
open scoped Vive.Surface.Pass.Recursion
variable {α β : Type}

inductive Collected (more : Cursor → Prop) (r : β → Cursor → Option α × β → Cursor → Prop) :
    β → Cursor → List α → β → Cursor → Prop
  | stop (no : ¬ more s) : Collected more r before s [] before s
  | visible (go : more s) (first : r before s (some x,mid) u) (rest : Collected more r mid u xs after t) :
      Collected more r before s (x :: xs) after t
  | hidden (go : more s) (first : r before s (none,mid) u) (rest : Collected more r mid u xs after t) :
      Collected more r before s xs after t

private abbrev Acc (α β : Type) := MProd β (Array α)

private def collectStep (more : Token → Bool) (read : β → Parse (Option α × β)) (a : Acc α β) :
    Parse (ForInStep (Acc α β)) := do
  if more (← peek) then
    let (value,updated) ← read a.fst
    if let some x := value then return .yield ⟨updated,a.snd.push x⟩
    else return .yield ⟨updated,a.snd⟩
  else return .done a

variable {read : β → Parse (Option α × β)}

private theorem collect_done : Reads (collectStep more read a) s (.done b) t ↔ ¬more (token s) ∧ a = b ∧ s = t := by
  simp [collectStep,reads_ite,Prod.exists,Option.exists,and_assoc,exists_and_left]

private theorem collect_more : Reads (collectStep more read a) s (.yield b) t ↔
    more (token s) ∧ ((∃ x, Reads (read a.fst) s (some x,b.fst) t ∧ b.snd = a.snd.push x) ∨
      (Reads (read a.fst) s (none,b.fst) t ∧ b.snd = a.snd)) := by
  cases b
  simp [collectStep,reads_ite,Prod.exists,Option.exists,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro (⟨_,_,h,rfl,rfl,rfl⟩ | ⟨x,_,_,h,rfl,rfl,rfl⟩)
    · exact .inr ⟨h,rfl⟩
    · exact .inl ⟨x,h,rfl⟩
  · rintro (⟨x,h,rfl⟩ | ⟨h,rfl⟩)
    · exact .inr ⟨x,_,_,h,rfl,rfl,rfl⟩
    · exact .inl ⟨_,_,h,rfl,rfl,rfl⟩

private theorem collected_of_steps (h : Steps (fun a => Reads (collectStep more read a)) a s b t) :
    ∃ xs, Collected (fun s => more (token s)) (fun q => Reads (read q)) a.fst s xs b.fst t ∧
      b.snd.toList = a.snd.toList ++ xs := by
  induction h with
  | done stop =>
    obtain ⟨no,rfl,rfl⟩ := collect_done.mp stop
    exact ⟨[],.stop no,by simp⟩
  | more next _ ih =>
    obtain ⟨xs,tail,eq⟩ := ih
    rcases collect_more.mp next with ⟨go,⟨x,head,new_⟩ | ⟨hidden,new_⟩⟩
    · exact ⟨_,.visible go head tail,by simpa [new_] using eq⟩
    · exact ⟨_,.hidden go hidden tail,by simpa [new_] using eq⟩

private theorem Collected.steps {more : Token → Bool} {read : β → Parse (Option α × β)}
    (h : Collected (fun s => more (token s)) (fun q => Reads (read q)) before s xs after t)
    (eq : ys.toList = saved.toList ++ xs) :
    Steps (fun a => Reads (collectStep more read a)) ⟨before,saved⟩ s ⟨after,ys⟩ t := by
  induction h generalizing saved with
  | stop no =>
    have e : ys = saved := by simpa using eq
    subst ys
    exact .done (collect_done.mpr ⟨no,rfl,rfl⟩)
  | @visible s before x mid u xs after t go head tail ih =>
    have rest := ih (saved := saved.push x) (by simpa using eq)
    exact .more (collect_more.mpr ⟨go,.inl ⟨x,head,rfl⟩⟩) rest
  | @hidden _ _ mid _ _ _ _ go head _ ih => exact Steps.more (y := ⟨mid,saved⟩) (collect_more.mpr ⟨go,.inr ⟨head,rfl⟩⟩) (ih eq)

theorem collect_iff {xs : Array α} : Reads (collect more before read) s (xs,after) t ↔
    Collected (fun s => more (token s)) (fun q => Reads (read q)) before s xs.toList after t := by
  change Reads (forIn Lean.Loop.mk ⟨before,#[]⟩ (fun _ => collectStep more read) >>= fun b => pure (b.snd,b.fst)) s (xs,after) t ↔ _
  rw [reads_bind]
  simp only [forIn_iff,reads_pure,Prod.mk.injEq,and_assoc]
  constructor
  · rintro ⟨b,_,h,rfl,rfl,rfl⟩
    obtain ⟨tail,collected,eq⟩ := collected_of_steps h
    rw [eq]
    exact collected
  · intro h
    exact ⟨⟨after,xs⟩,t,h.steps rfl,rfl,rfl,rfl⟩

/-- Consecutive value reads, ending at the first token outside the section. -/
inductive Series (more : Cursor → Prop) (r : Cursor → α → Cursor → Prop) :
    Cursor → List α → Cursor → Prop
  | stop (no : ¬more s) : Series more r s [] s
  | next (go : more s) (first : r s x u) (rest : Series more r u xs t) : Series more r s (x :: xs) t

theorem Series.end_ (h : Series more r s xs t) : ¬more t := by induction h <;> assumption

inductive Updates (link : β → α → β → Prop) : β → List α → β → Prop
  | nil : Updates link state [] state
  | cons (head : link state x mid) (tail : Updates link mid xs after) : Updates link state (x :: xs) after

def Publishes (read : β → Parse (Option α × β)) (valid : Cursor → α → Cursor → Prop)
    (link : β → α → β → Prop) : Prop :=
  ∀ a s value b t, Reads (read a) s (value,b) t ↔ ∃ x, value = some x ∧ valid s x t ∧ link a x b

theorem collected_visible (ok : Publishes read r link) :
    Collected more (fun q => Reads (read q)) before s xs after t ↔ Series more r s xs t ∧ Updates link before xs after := by
  constructor
  · intro h
    induction h with
    | stop no => exact ⟨.stop no,.nil⟩
    | visible go head _ ih =>
      obtain ⟨y,eq,first,next⟩ := (ok ..).mp head
      cases Option.some.inj eq
      exact ⟨.next go first ih.1,.cons next ih.2⟩
    | hidden _ head => obtain ⟨_,bad,_⟩ := (ok ..).mp head; cases bad
  · rintro ⟨series,links⟩
    induction series generalizing before with
    | stop no => cases links; exact .stop no
    | next go head tail ih =>
      cases links with
      | cons link rest => exact .visible go ((ok ..).mpr ⟨_,rfl,head,link⟩) (ih rest)

theorem collect_visible (ok : Publishes read r link) :
    Reads (collect more before read) s (xs,after) t ↔
      Series (fun s => more (token s)) r s xs.toList t ∧ Updates link before xs.toList after :=
  collect_iff.trans (collected_visible ok)

theorem Series.span (h : Series more r s xs t)
    (valid : ∀ {s x t}, r s x t → Span s t) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ first _ ih => exact (valid first).trans ih

private theorem trivialLinks (xs : List α) : Updates (fun (_ : Unit) _ _ => True) () xs () := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons trivial ih

/-- Read exactly the consecutive section, with an independent relation
    for the syntax and value of each item. -/
theorem manyWhile_iff {p : Parse α} (item : ∀ {s x t}, Reads p s x t ↔ r s x t) :
    Reads (Vive.Surface.Parser.manyWhile more p) s xs t ↔ Series (fun s => more (token s)) r s xs.toList t := by
  let step := fun (_ : Unit) => do return (some (← p), ())
  have published : Publishes step r (fun _ _ _ => True) := by
    rintro ⟨⟩ s x ⟨⟩ t
    simp [step,item,eq_comm,and_comm]
  change Reads (collect more () step >>= fun x => pure x.1) s xs t ↔ _
  simp [Prod.exists,collect_visible published,and_assoc]
  exact fun _ => ⟨(),trivialLinks xs.toList⟩

end ViveProofs.Parser.Declarations
