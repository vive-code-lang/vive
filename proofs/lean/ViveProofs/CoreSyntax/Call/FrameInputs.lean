-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Protected
import ViveProofs.CoreSyntax.Layouts.Cuts

/-! A call's group expansion uses the frame schemas in the
    original modules and the member-name table computed from
    its own header. Each ordinary operand passes through intact. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Source (Module Declaration Line statement)
open Vive.Frontend.Layouts (bindWords bindingLines)
open Layouts (Matches Segments)
open Layouts.Cuts (Item Region directOperand)
open Schemas (Collection marked)
open Schemas.Groups (Expansion BodyMap)

def FrameArgs (ms : List Module) (file : String) (d : Declaration) (args expanded : List String) :=
  args = expanded ∨ ∃ fs p q ns, Collection ms fs ∧ d.procedure = some p ∧ Expansion fs file p q ns ∧
    Region fs ns directOperand args expanded

private theorem unmarked (no : ¬marked '%' w) (h : Item fs ns w xs) : xs = [w] := by
  rcases h with ⟨_,u,_⟩ | h
  · exact (no u.marker).elim
  · exact h.2

private theorem plain_ (h : Segments (Item fs ns) args xs) (plain : ∀ w ∈ args, ¬marked '%' w) : xs = args := by
  obtain ⟨blocks,terms,rfl⟩ := h
  induction terms with
  | nil => rfl
  | cons item _ ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp plain
    simp [unmarked h item,ih tail]

theorem FrameArgs.verbatim (h : FrameArgs ms file d args xs)
    (plain : ∀ w ∈ args.takeWhile directOperand, ¬marked '%' w) : xs = args := by
  rcases h with rfl | ⟨_,_,_,_,_,_,_,_,s,rfl⟩
  · rfl
  rw [plain_ s plain,List.takeWhile_append_dropWhile]

private theorem transformed (schemas : Collection ms fs) (ok : bindingLines fs ns a = .ok b)
    (words : (statement a.words).2 = op :: target :: args)
    (perm : op.startsWith "call.permit[") :
    ∃ xs, (statement b.words).2 = op :: target :: xs ∧ Region fs ns directOperand args xs := by
  have pre := (Text.startsWith_iff ..).mp perm
  unfold bindingLines at ok
  cases form : a.content with
  | invoke c =>
    simp only [Line.words,form,Vive.Source.Instruction.words,Body.statement_plain (w := "call") (by decide)] at words
    rw [←(List.cons.inj words).1] at pre
    obtain ⟨_,e⟩ := pre
    cases e
  | text =>
    simp only [form,pure_bind] at ok
    cases src : statement a.words with
    | mk label ws =>
      rw [src] at ok words
      change ws = _ at words
      subst ws
      obtain ⟨out,bind,ok⟩ := Vive.Core.Result.bind_ok ok
      cases ok
      have join := Layouts.attach_label (Body.statement_iff.mp src) (Layouts.bind_command bind)
      obtain ⟨us,m,eq⟩ := (Layouts.Cuts.direct_iff schemas (.inr pre)).mp bind
      refine ⟨us,?_,m⟩
      change (statement (Layouts.attach label out)).2 = _
      rw [join,←eq]

theorem frame_args {i : Nat} (h : BodyMap ms file d out) (hit : d.body[i]? = some ln)
    (words : (statement ln.words).2 = op :: target :: args)
    (perm : op.startsWith "call.permit[") :
    ∃ row xs, out[i]? = some row ∧ Layouts.Authored ln row ∧
      (statement row.words).2 = op :: target :: xs ∧ FrameArgs ms file d args xs := by
  rcases h with rfl | ⟨fs,p,q,ns,schemas,sig,header,sub⟩
  · exact ⟨ln,args,hit,.refl _,words,.inl rfl⟩
  have lanes := Matches.array (fun _ _ h => h) sub
  obtain ⟨row,pos,replace⟩ := lanes.forward (i := i) (by simpa using hit)
  obtain ⟨xs,term,steps⟩ := transformed schemas replace words perm
  exact ⟨row,xs,by simpa using pos,Layouts.binding replace,term,.inr ⟨fs,p,q,ns,schemas,sig,header,steps⟩⟩

end ViveProofs.CoreSyntax.Call.Forwarding
