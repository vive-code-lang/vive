-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Cut
import ViveProofs.CoreSyntax.Frame.Groups.Member
import ViveProofs.CoreSyntax.Layouts.Binding

/-! Bind each named group in a physical call to every storage
    position of the selected frame, in declaration order. The
    caller's member table supplies private or public spellings. -/
namespace ViveProofs.CoreSyntax.Layouts.Cuts
open Vive.FrameSyntax (Frame cutTokens)
open Vive.Frontend.Layouts (MemberNames bindArguments bindWords)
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
  if w.startsWith "%" then return (←cutTokens fs [w]).map (Schemas.Groups.binding ns)
  return [w]

def Item (fs : List Frame) (ns : MemberNames) (w : String) (xs : List String) :=
  (∃ u, Chosen fs w u ∧ xs = (Schemas.names u.frame).map (Schemas.Groups.binding ns)) ∨ (¬marked '%' w ∧ xs = [w])

private theorem item_iff (schemas : Collection ms fs) : bindOne fs ns w = .ok xs ↔ Item fs ns w xs := by
  by_cases sign : w.startsWith "%"
  · have tag : marked '%' w := Schemas.marked_iff.mp sign
    simp [bindOne,sign,bind_iff,one schemas tag,Item,tag,pure,Except.pure]
    exact ⟨fun ⟨_,⟨u,h,e⟩,r⟩ => ⟨u,h,e ▸ r.symm⟩,fun ⟨u,h,r⟩ => ⟨_,⟨u,h,rfl⟩,r.symm⟩⟩
  · have no : ¬marked '%' w := fun h => sign (Schemas.marked_iff.mpr h)
    have off : ∀ u, ¬Chosen fs w u := fun _ h => no h.marker
    simp [bindOne,sign,Item,no,off,pure,Except.pure,bind,Except.bind]
    simp [eq_comm]

theorem bindArguments_iff (schemas : Collection ms fs) :
    bindArguments fs ns ws = .ok xs ↔ Segments (Item fs ns) ws xs :=
  Segments.flatMapM_iff (fun _ _ => item_iff schemas)

def Step (fs : List Frame) (ns : MemberNames) (op : String) (ws xs : List String) :=
  (Calling op ∧ Segments (Item fs ns) ws xs) ∨ (¬Calling op ∧ xs = ws)

theorem bindWords_iff (schemas : Collection ms fs) :
    bindWords fs ns (op::ws) = .ok (op::xs) ↔ Step fs ns op ws xs := by
  have guard_ : (Vive.Frontend.Layouts.directCall op || ["fork","dispatch","taildispatch","parallel"].contains op) ↔ Calling op :=
    by simp only [Bool.or_eq_true,directCall_iff,List.contains_iff_mem,Calling]
  unfold bindWords Step
  dsimp only
  by_cases selected : Calling op <;>
    simp only [guard_,selected,if_true,if_false,pure_bind,bind_iff,pure,Except.pure,Except.ok.injEq,List.cons.injEq,
      true_and,not_true_eq_false,not_false_eq_true,false_and,false_or,or_false,bindArguments_iff schemas]
  all_goals simp [eq_comm]

theorem direct_iff (schemas : Collection ms fs) (mode : DirectCall op) :
    bindWords fs ns (op::ws) = .ok (op::xs) ↔ Segments (Item fs ns) ws xs := by
  have yes : Calling op := .inl mode
  simp [bindWords_iff schemas,Step,yes]

end ViveProofs.CoreSyntax.Layouts.Cuts
