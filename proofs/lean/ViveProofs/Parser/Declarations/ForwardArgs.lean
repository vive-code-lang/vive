-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Literal
import ViveProofs.Parser.Declarations.Members
import ViveProofs.Parser.Declarations.Names

/-! A forwarding argument binds a formal to one scalar literal. Commas
separate arguments and require a following argument. Formals occur once
each and retain their input order. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor Expr Parse expression accept expect)
open Vive.Surface.Parser (scalarExpr readBinding forwardedBindings duplicate)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref)
open Std (HashSet)
open scoped Vive.Surface.Pass.Recursion
local infixr:60 " ⋅ " => Rule.seq

abbrev Arg := Token × Expr

def ScalarRead (s : Cursor) (e : Expr) (t : Cursor) := ReadExpr 1 s e t ∧ scalarExpr e

inductive Binding (atom : Cursor → Expr → Cursor → Prop) (s : Cursor) : Arg → Cursor → Prop
  | bound (name : Named s (token s).text) (colon : (token (advance s)).text = ":")
      (unsigned_ : (token (advance (advance s))).text ≠ "-")
      (value : atom (advance (advance s)) v t) : Binding atom s (token s, v) t

def Bindings (atom : Cursor → Expr → Cursor → Prop) (s : Cursor) (args : Array Arg) (t : Cursor) :=
  Parens (Binding atom) s args.toList t ∧ (keys args.toList).Nodup

theorem readBinding_iff : ChecksKeys readBinding (Binding ScalarRead) := by
  intro ns s x t
  simp [readBinding,duplicate,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro ⟨name,unused,colon,sign,v,u,read,scalar,rfl,rfl⟩
    exact ⟨.bound name colon sign ⟨read,scalar⟩,unused⟩
  · rintro ⟨⟨name,colon,sign,read,scalar⟩,unused⟩
    exact ⟨name,unused,colon,sign,_,_,read,scalar,rfl,rfl⟩

theorem Binding.span (b : Binding atom s a t) (move : Advancing atom) : Span s t := by
  obtain ⟨_,_,_,val⟩ := b
  exact (Span.advance.trans .advance).trans (move val)

theorem Bindings.span (args : Bindings atom s xs t) (move : Advancing atom) : Span s t :=
  args.1.span (fun b => b.span move)

theorem Literal.span (v : Literal s e t) : Span s t := by
  induction v with
  | number | boolean => exact .advance
  | wrapped _ _ _ _ ih => exact (Span.advance.trans ih).trans .advance

theorem scalar_span : Advancing ScalarRead := fun h => readExpr_framed 1 h.1

private theorem Bindings.map (args : Bindings atom s xs t) (move : Advancing atom) (mode : s.logicalFrame = false)
    (f : ∀ u e v, u.logicalFrame = false → atom u e v → other u e v) : Bindings other s xs t := by
  refine ⟨args.1.mapWithin (fun b => b.span move) ?_,args.2⟩
  rintro u _ v before ⟨name,colon,sign,val⟩
  exact .bound name colon sign (f _ _ _ (before.logical.trans mode) val)

theorem Bindings.literal (mode : s.logicalFrame = false) : Bindings ScalarRead s xs t ↔ Bindings Literal s xs t :=
  ⟨fun h => h.map scalar_span mode (fun _ _ _ m => (literal_iff m).mp),
   fun h => h.map (fun a => a.span) mode (fun _ _ _ m => (literal_iff m).mpr)⟩

namespace BindingLoop
private abbrev Acc := MProd (HashSet String) (Array Arg)
private def add (a : Acc) (x : Arg) : Acc := ⟨a.fst.insert x.1.text,a.snd.push x⟩

private def step (a : Acc) : Parse (ForInStep Acc) := do
  let x ← readBinding a.fst
  if ← accept "," then return .yield (add a x) else return .done (add a x)

private theorem step_done : Reads (step a) s (.done b) t ↔
    ∃ x, Binding ScalarRead s x t ∧ a.fst.contains x.1.text = false ∧ (token t).text ≠ "," ∧ add a x = b := by
  have iff_ := readBinding_iff
  unfold ChecksKeys at iff_
  simp [step,iff_,and_assoc,and_comm,and_left_comm,exists_and_left]

private theorem step_more : Reads (step a) s (.yield b) t ↔
    ∃ x u, Binding ScalarRead s x u ∧ a.fst.contains x.1.text = false ∧
      (token u).text = "," ∧ advance u = t ∧ add a x = b := by
  have iff_ := readBinding_iff
  unfold ChecksKeys at iff_
  simp [step,iff_,and_assoc,and_comm,and_left_comm,exists_and_left]

private theorem of_steps (steps : Steps (fun a => Reads (step a)) a s b t) :
    ∃ xs, Separated (Binding ScalarRead) s xs t ∧ Fresh a.fst (keys xs) ∧ b.snd.toList = a.snd.toList ++ xs := by
  induction steps with
  | done stop =>
    obtain ⟨x,head,unused,no,rfl⟩ := step_done.mp stop
    exact ⟨[x],.first head (.stop no),by simp [Fresh,keys,unused],by simp [add]⟩
  | more next _ ih =>
    obtain ⟨x,u,head,unused,comma,rfl,rfl⟩ := step_more.mp next
    obtain ⟨ys,body,fresh,arr⟩ := ih
    cases body with
    | first y tail =>
      exact ⟨_,.first head (.more comma y tail),fresh_cons.mpr ⟨unused,fresh⟩,by simpa [add] using arr⟩

private theorem steps_of (head : Binding ScalarRead s x u) (tail : Commas (Binding ScalarRead) u xs t)
    (a : Acc) (fresh : Fresh a.fst (keys (x :: xs))) :
    ∃ b, Steps (fun a => Reads (step a)) a s b t ∧ b.snd.toList = a.snd.toList ++ x :: xs := by
  induction tail generalizing s x a with
  | stop no =>
    have h := (fresh_cons.mp fresh).1
    exact ⟨_,.done (step_done.mpr ⟨x,head,h,no,rfl⟩),by simp [add]⟩
  | more comma next _ ih =>
    obtain ⟨h,tail⟩ := fresh_cons.mp fresh
    obtain ⟨b,steps,arr⟩ := ih next (add a x) tail
    exact ⟨b,.more (step_more.mpr ⟨x,_,head,h,comma,rfl,rfl⟩) steps,by simpa [add] using arr⟩

private def rest : Parse (Array Arg) := do
  let a ← forIn Lean.Loop.mk (⟨∅,#[]⟩ : Acc) (fun _ => step)
  expect ")"
  return a.snd

private theorem rest_iff : Reads rest s xs t ↔ ∃ u, Separated (Binding ScalarRead) s xs.toList u ∧
    (keys xs.toList).Nodup ∧ (token u).text = ")" ∧ advance u = t := by
  simp [rest,forIn_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨b,u,steps,cl,rfl,rfl⟩
    obtain ⟨ys,body,fresh,arr⟩ := of_steps steps
    rw [arr]
    exact ⟨u,body,fresh.1,cl,rfl⟩
  · rintro ⟨u,body,distinct_,cl,rfl⟩
    generalize eq : xs.toList = ys at body distinct_
    obtain ⟨head,tail⟩ := body
    obtain ⟨b,steps,arr⟩ := steps_of head tail ⟨∅,#[]⟩ ⟨distinct_,by simp⟩
    exact ⟨b,u,steps,cl,rfl,by simpa [←eq] using arr⟩

theorem bindings_iff : Reads forwardedBindings s args t ↔ Bindings ScalarRead s args t := by
  change Reads (do expect "("; if ← accept ")" then return #[] else rest) s args t ↔ _
  simp [rest_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨op,(⟨start,u,body,distinct_,cl,rfl⟩ | ⟨cl,rfl,rfl⟩)⟩
    · exact ⟨.items op start body cl,distinct_⟩
    · exact ⟨.empty op cl,by simp [keys]⟩
  · rintro ⟨parens,distinct_⟩
    generalize eq : args.toList = ys at parens distinct_
    cases parens with
    | empty op cl => exact ⟨op,.inr ⟨cl,by simpa using eq,rfl⟩⟩
    | items op start body cl => exact ⟨op,.inl ⟨start,_,eq ▸ body,distinct_,cl,rfl⟩⟩
end BindingLoop

theorem forwardedBindings_iff (mode : s.logicalFrame = false) :
    Reads forwardedBindings s args t ↔ Bindings Literal s args t :=
  BindingLoop.bindings_iff.trans (Bindings.literal mode)

private def binding := Rule.token "IDENT" ⋅ literal ":" ⋅ ref "forwarding-literal"
def argumentShapes := ("literal-binding",binding) :: literalShapes

private theorem Binding.syntax (h : Binding Literal s x t) (ok : Supplies g argumentShapes)
    (plain : PlainNames s) : Syntax g (ref "literal-binding") s t := by
  obtain ⟨name,colon,_,atom⟩ := h
  have value := atom.syntax (fun n r mem => ok n r (List.mem_cons_of_mem _ mem))
  exact ((Syntax.ident (plain _ name)).seq ((Syntax.literal colon).seq value)).grant
    (ok "literal-binding" binding (by simp [argumentShapes]))

theorem Bindings.syntax (h : Bindings Literal s args t) (ok : Supplies g argumentShapes)
    (plain : PlainNames s) : Syntax g (parensShape (ref "literal-binding")) s t :=
  h.1.syntax (fun b => b.span (fun a => a.span)) (fun b => b.syntax ok) plain

end ViveProofs.Parser.Declarations
