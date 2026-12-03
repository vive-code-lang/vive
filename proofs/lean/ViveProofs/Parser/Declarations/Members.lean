-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Lists

/-! Braced member lists. Records concatenate their semicolon-terminated
fields. Variants use a comma between alternatives and may finish with one.
Both readers preserve member order and require pairwise distinct names. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Parse Token accept peek expect)
open Vive.Surface.Parser (members)
open scoped Vive.Surface.Pass.Recursion
open Std (HashSet)
variable {α : Type}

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

def keys (xs : List (Token × α)) : List String := xs.map (·.1.text)

inductive Members (r : Cursor → (Token × α) → Cursor → Prop) (commas : Bool)
    (s : Cursor) (xs : List (Token × α)) : Cursor → Prop
  | braced (op : (token s).text = "{") (items : Interior r commas (advance s) xs t)
      (unique_ : (keys xs).Nodup) (cl : (token t).text = "}") : Members r commas s xs (advance t)

def ChecksKeys (p : HashSet String → Parse (Token × α)) (r : Cursor → (Token × α) → Cursor → Prop) :=
  ∀ ns s x t, Reads (p ns) s x t ↔ r s x t ∧ ns.contains x.1.text = false

private def Clean (ns : HashSet String) (xs : List (Token × α)) : Prop :=
  (keys xs).Nodup ∧ ∀ k ∈ keys xs, ns.contains k = false

@[local simp] private theorem clean_nil : Clean ns ([] : List (Token × α)) := by simp [Clean,keys]
@[local simp] private theorem clean_empty : Clean ∅ xs ↔ (keys xs).Nodup := by simp [Clean]

@[local simp] private theorem clean_cons : Clean ns (x :: xs) ↔
    ns.contains x.1.text = false ∧ Clean (ns.insert x.1.text) xs := by
  unfold Clean
  rw [show keys (x :: xs) = x.1.text :: keys xs from rfl, List.nodup_cons]
  simp only [HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨uniq,tail⟩,head,disjoint⟩
    exact ⟨head,tail,fun k hk => ⟨fun eq => uniq (eq ▸ hk),disjoint k hk⟩⟩
  · rintro ⟨head,tail,disjoint⟩
    exact ⟨⟨fun h => (disjoint _ h).1 rfl,tail⟩,head,fun k hk => (disjoint k hk).2⟩

private abbrev Acc (α : Type) := MProd (HashSet String) (Array (Token × α))

private def add (a : Acc α) (x : Token × α) : Acc α := ⟨a.fst.insert x.1.text,a.snd.push x⟩

private def step (commas : Bool) (p : HashSet String → Parse (Token × α)) (a : Acc α) :
    Parse (ForInStep (Acc α)) := do
  if (← peek).text != "}" then
    let x ← p a.fst
    if commas then
      unless ← accept "," do return .done (add a x)
    return .yield (add a x)
  return .done a

private theorem step_done (ok : ChecksKeys p r) : Reads (step c p a) s (.done b) t ↔
    ((token s).text = "}" ∧ a = b ∧ s = t) ∨
    (c = true ∧ (token s).text ≠ "}" ∧ ∃ x, r s x t ∧ a.fst.contains x.1.text = false ∧
      (token t).text ≠ "," ∧ add a x = b) := by
  unfold ChecksKeys at ok
  cases c <;> by_cases e : (token s).text = "}" <;> simp [step,e,ok,and_assoc,and_comm,and_left_comm,exists_and_left]

private theorem step_more (ok : ChecksKeys p r) : Reads (step c p a) s (.yield b) t ↔
    (token s).text ≠ "}" ∧ ∃ x u, r s x u ∧ a.fst.contains x.1.text = false ∧ Join c u t ∧ add a x = b := by
  have bare (u t) : Join false u t ↔ u = t := ⟨fun j => by cases j; rfl, fun e => e ▸ .bare⟩
  have comma (u t) : Join true u t ↔ (token u).text = "," ∧ advance u = t :=
    ⟨fun j => by cases j; exact ⟨by assumption,rfl⟩, fun ⟨c,e⟩ => e ▸ .comma c⟩
  unfold ChecksKeys at ok
  cases c <;> by_cases e : (token s).text = "}" <;> simp [step,e,ok,bare,comma,and_assoc,and_comm,and_left_comm,exists_and_left]

private theorem of_steps (ok : ChecksKeys p r) (steps : Steps (fun a => Reads (step c p a)) a s b t) :
    ∃ ys, Interior r c s ys t ∧ Clean a.fst ys ∧ b.snd.toList = a.snd.toList ++ ys := by
  induction steps with
  | done stop =>
    rcases (step_done ok).mp stop with ⟨cl,rfl,rfl⟩ | ⟨commas,op,x,item,unused,end_,rfl⟩
    · exact ⟨[],.finish cl,clean_nil,by simp⟩
    · exact ⟨[x],.last commas op item end_,by simp [unused],by simp [add]⟩
  | more next _ ih =>
    obtain ⟨op,x,u,item,unused,sep,rfl⟩ := (step_more ok).mp next
    obtain ⟨ys,rest,clean,arr⟩ := ih
    exact ⟨x :: ys,.next op item sep rest,clean_cons.mpr ⟨unused,clean⟩,by simpa [add] using arr⟩

private theorem Interior.steps (ok : ChecksKeys p r) (h : Interior r c s ys t) (a : Acc α)
    (clean : Clean a.fst ys) :
    ∃ b, Steps (fun a => Reads (step c p a)) a s b t ∧ b.snd.toList = a.snd.toList ++ ys := by
  induction h generalizing a with
  | finish cl => exact ⟨a,.done ((step_done ok).mpr (.inl ⟨cl,rfl,rfl⟩)),by simp⟩
  | last commas op item last =>
    exact ⟨_,.done ((step_done ok).mpr (.inr ⟨commas,op,_,item,(clean_cons.mp clean).1,last,rfl⟩)),by simp [add]⟩
  | @next s x u v ys t op item sep rest ih =>
    obtain ⟨unused,tail⟩ := clean_cons.mp clean
    obtain ⟨b,steps,arr⟩ := ih (add a x) tail
    exact ⟨b,.more ((step_more ok).mpr ⟨op,x,u,item,unused,sep,rfl⟩) steps,by simpa [add] using arr⟩

theorem members_iff {xs : Array (Token × α)} (ok : ChecksKeys p r) : Reads (members c p) s xs t ↔ Members r c s xs.toList t := by
  let initial : Acc α := ⟨∅,#[]⟩
  change Reads (expect "{" >>= fun _ => forIn Lean.Loop.mk initial (fun _ => step c p) >>= fun acc =>
    expect "}" >>= fun _ => pure acc.snd) s xs t ↔ _
  simp [forIn_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨op,b,u,steps,cl,rfl,rfl⟩
    obtain ⟨ys,body,clean,arr⟩ := of_steps ok steps
    have e : b.snd.toList = ys := arr
    rw [e]
    exact .braced op body (clean_empty.mp clean) cl
  · rintro ⟨op,body,distinct_,cl⟩
    obtain ⟨b,steps,arr⟩ := body.steps ok initial (clean_empty.mpr distinct_)
    exact ⟨op,b,_,steps,cl,rfl,by simpa [initial] using arr⟩

theorem Interior.span (h : Interior r c s xs t) (move : Advancing r) : Span s t := by
  induction h with
  | finish => exact .refl
  | last _ _ item => exact move item
  | next _ item join _ ih =>
    cases join with
    | bare => exact (move item).trans ih
    | comma => exact ((move item).trans .advance).trans ih

theorem Members.span (h : Members r c s xs t) (move : Advancing r) : Span s t := by
  obtain ⟨_,body,_,_⟩ := h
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
