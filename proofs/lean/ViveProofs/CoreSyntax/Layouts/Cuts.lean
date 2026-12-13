-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Cut
import ViveProofs.CoreSyntax.Frame.Groups.Member
import ViveProofs.CoreSyntax.Layouts.Binding

/-! Bind each named group in a physical call to every storage
    position of the selected frame, in declaration order. The
    caller's member table supplies private or public spellings. -/
namespace ViveProofs.CoreSyntax.Layouts.Cuts
open Vive.FrameSyntax (Frame cutTokens)
open Vive.Frontend.Layouts (MemberNames bindPrefix bindInputs bindArguments bindWords)
open Schemas (Chosen Collection marked)
open Header (bind_iff)

private theorem one (schemas : Collection ms fs) (tag : marked '%' w) :
    cutTokens fs [w] = .ok xs ↔ ∃ u, Chosen fs w u ∧ xs = Schemas.names u.frame := by
  constructor
  · intro ok
    obtain ⟨_,pairs,rfl⟩ := (Schemas.cut_iff schemas).mp ok
    cases pairs with
    | cons h tail =>
      cases tail
      rcases h with ⟨u,which,rfl⟩ | ⟨off,_⟩
      · exact ⟨u,which,by simp⟩
      · contradiction
  · rintro ⟨u,which,rfl⟩
    exact Schemas.takes_all schemas which

private def bindOne (fs : List Frame) (ns : MemberNames) (w : String) : Except String (List String) := do
  if "%".isPrefixOf w then return (←cutTokens fs [w]).map (Schemas.Groups.binding ns)
  return [w]

def Item (fs : List Frame) (ns : MemberNames) (w : String) (xs : List String) :=
  (∃ u, Chosen fs w u ∧ xs = (Schemas.names u.frame).map (Schemas.Groups.binding ns)) ∨ (¬marked '%' w ∧ xs = [w])

private theorem item_iff (schemas : Collection ms fs) : bindOne fs ns w = .ok xs ↔ Item fs ns w xs := by
  simp only [bindOne, Text.isPrefixOf_eq]
  by_cases sign : w.startsWith "%"
  · have tag : marked '%' w := Schemas.marked_iff.mp sign
    simp [sign,bind_iff,one schemas tag,Item,tag,pure,Except.pure]
    exact ⟨fun ⟨_,⟨u,h,e⟩,r⟩ => ⟨u,h,e ▸ r.symm⟩,fun ⟨u,h,r⟩ => ⟨_,⟨u,h,rfl⟩,r.symm⟩⟩
  · have no : ¬marked '%' w := fun h => sign (Schemas.marked_iff.mpr h)
    have off : ∀ u, ¬Chosen fs w u := fun _ h => no h.marker
    simp [sign,Item,no,off,pure,Except.pure,bind,Except.bind]
    simp [eq_comm]

theorem bindArguments_iff (schemas : Collection ms fs) :
    bindArguments fs ns ws = .ok xs ↔ Segments (Item fs ns) ws xs :=
  Segments.flatMapM_iff (fun _ _ => item_iff schemas)

def directOperand (w : String) := !["->","else","?"].contains w

def Region (fs : List Frame) (ns : MemberNames) (keep : String → Bool) (ws us : List String) :=
  ∃ xs, Segments (Item fs ns) (ws.takeWhile keep) xs ∧ xs ++ ws.dropWhile keep = us

abbrev UntilArrow (fs : List Frame) (ns : MemberNames) := Region fs ns (· != "->")

def DirectArgs (fs : List Frame) (ns : MemberNames) (args out : List String) :=
  match args with
  | [] => [] = out
  | target :: ws => ∃ xs, Region fs ns directOperand ws xs ∧ target :: xs = out

def Joined (fs : List Frame) (ns : MemberNames) (op : String) (args out : List String) :=
  match op,args with
  | "fork", left :: right :: "with" :: ws => ∃ xs, UntilArrow fs ns ws xs ∧ left :: right :: "with" :: xs = out
  | "dispatch", tag :: "in" :: ws =>
    match ws.dropWhile (· != "with") with
    | "with" :: rest => ∃ xs, UntilArrow fs ns rest xs ∧ tag :: "in" :: (ws.takeWhile (· != "with") ++ "with" :: xs) = out
    | _ => args = out
  | "parallel", left :: ws =>
    match ws.dropWhile (· != "|") with
    | "|" :: right :: rest => ∃ xs ys, Segments (Item fs ns) (ws.takeWhile (· != "|")) xs ∧ UntilArrow fs ns rest ys ∧
        left :: (xs ++ "|" :: right :: ys) = out
    | _ => args = out
  | _,_ =>
    match Vive.Source.Targets.handlerVerbs.lookup op with
    | none => args = out
    | some handler =>
      let n := 3 + handler.extraBounds
      ∃ xs, Region fs ns directOperand (args.drop n) xs ∧ args.take n ++ xs = out

def Step (fs : List Frame) (ns : MemberNames) (op : String) (ws xs : List String) :=
  (DirectCall op ∧ DirectArgs fs ns ws xs) ∨ (¬DirectCall op ∧ Joined fs ns op ws xs)

theorem region_iff (schemas : Collection ms fs) :
    bindPrefix fs ns keep ws = .ok out ↔ Region fs ns keep ws out := by
  simp [bindPrefix,Region,span_eq,bind_iff,bindArguments_iff schemas,pure,Except.pure]

theorem inputs_iff (schemas : Collection ms fs) : bindInputs fs ns op ws = .ok out ↔ Step fs ns op ws out := by
  unfold bindInputs Step
  by_cases mode : DirectCall op
  · simp only [directCall_iff,mode,if_true,true_and,not_true_eq_false,false_and,or_false]
    cases ws <;> simp only [DirectArgs,bind_iff,region_iff schemas,pure,Except.pure,Except.ok.injEq] <;> rfl
  simp only [directCall_iff,mode,if_false,not_false_eq_true,false_and,true_and,false_or,pure_bind]
  unfold Joined directOperand
  split
  all_goals simp_all [span_eq,bind_iff,region_iff schemas,bindArguments_iff schemas,pure,Except.pure,UntilArrow]
  all_goals split <;> simp_all [-List.lookup_eq_none_iff,bind_iff,region_iff schemas,bindArguments_iff schemas,pure,Except.pure]

theorem bindWords_iff (schemas : Collection ms fs) :
    bindWords fs ns (op::ws) = .ok (op::xs) ↔ Step fs ns op ws xs := by
  simp [bindWords,bind_iff,inputs_iff schemas,pure,Except.pure]

theorem direct_iff (schemas : Collection ms fs) (mode : DirectCall op) :
    bindWords fs ns (op::target::ws) = .ok out ↔ ∃ xs, Region fs ns directOperand ws xs ∧ op :: target :: xs = out := by
  simp [bindWords,bind_iff,inputs_iff schemas,Step,mode,DirectArgs,pure,Except.pure]
  constructor
  · rintro ⟨_,⟨xs,h,rfl⟩,e⟩; exact ⟨xs,h,e⟩
  · rintro ⟨xs,h,e⟩; exact ⟨_,⟨xs,h,rfl⟩,e⟩

end ViveProofs.CoreSyntax.Layouts.Cuts
