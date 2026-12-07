-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Spellings
import ViveProofs.Parser.Family.Parameters

/-! A local constant reads its entire physical initializer line.
    The following sibling starts the scope of the selected digits or member name. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (binder lineEnd)

def OnLine (ts : Array Token) (n i : Nat) :=
  ∃ h : i < ts.size, ts[i].line = n ∧ ts[i].text ≠ "<eof>"

def Line (ts : Array Token) (n start stop : Nat) :=
  start ≤ stop ∧ ¬OnLine ts n stop ∧ ∀ j, start ≤ j → j < stop → OnLine ts n j

theorem lineEnd_iff : lineEnd ts n i = last ↔ Line ts n i last := by
  by_cases more : OnLine ts n i
  · obtain ⟨live,here,word⟩ := more
    rw [lineEnd,dif_pos live,if_pos (by simp [here,word]),lineEnd_iff]
    constructor
    · rintro ⟨le,stop,rest⟩
      refine ⟨by omega,stop,?_⟩
      intro j lo hi
      by_cases eq : i = j
      · subst j; exact ⟨live,here,word⟩
      · exact rest j (by omega) hi
    · rintro ⟨le,stop,rest⟩
      have ne : i ≠ last := fun eq => stop (eq ▸ ⟨live,here,word⟩)
      exact ⟨by omega,stop,fun j lo => rest j (by omega)⟩
  · have done : lineEnd ts n i = i := by
      rw [lineEnd]
      split
      · rename_i h
        have no : ¬(ts[i].line = n ∧ ts[i].text ≠ "<eof>") := fun hit => more ⟨h,hit⟩
        simp [no]
      · rfl
    rw [done]
    constructor
    · rintro rfl; exact ⟨Nat.le_refl _,more,by intros; omega⟩
    · rintro ⟨le,_,used⟩
      exact Nat.le_antisymm le (Nat.le_of_not_gt fun lt => more (used i (by omega) lt))
termination_by ts.size-i

def LineValue (books : Frame.DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) (start : Nat) (n : Int) (stop : Nat) :=
  Line ts site.line start stop ∧ NamedValue books path (ts.extract start stop) site n

theorem atLine_iff :
    Frame.StaticWord.atLine books path ts site start = .ok (n,stop) ↔ LineValue books path ts site start n stop := by
  simp [Frame.StaticWord.atLine,bind_result,named_iff,LineValue,←lineEnd_iff,pure,Except.pure,and_assoc]
  constructor
  · rintro ⟨_,v,rfl,rfl⟩; exact ⟨rfl,v⟩
  · rintro ⟨rfl,v⟩; exact ⟨_,v,rfl,rfl⟩

def Binding (books : Frame.DeclarationFamily.BookSource) (path : String) (ts : Array Token) (i : Nat) (key text : String) (stop : Nat) :=
  ∃ t n, Family.Binder true {path,tokens:=ts,pos:=i+2} key t ∧ (token t).text = "=" ∧
    Line ts ts[i]!.line (t.pos+1) stop ∧ BindingValue books path (ts.extract (t.pos+1) stop) ts[i]!.toSite n text

theorem Binding.progress (h : Binding books path ts i key text stop) : i < stop := by
  obtain ⟨t,_,name,_,run,_⟩ := h
  have pos : i+2 < t.pos := name.span.2
  have := run.1
  omega

private theorem binder_iff : Pass.finish binder s = .ok (key,u) ↔
    ∃ t, Family.Binder true s key t ∧ (token t).text = "=" ∧ advance t = u := by
  rw [finish_iff]
  change Reads (Frame.Family.parameter true >>= fun x => expect "=" >>= fun _ => pure x) s key u ↔ _
  simp [Family.binder_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,t,h,mark,next_,rfl⟩; exact ⟨t,h,mark,next_⟩
  · rintro ⟨t,h,mark,next_⟩; exact ⟨key,t,h,mark,next_,rfl⟩

theorem binding_iff : Frame.StaticWord.read books path ts i = .ok (key,text,stop) ↔ Binding books path ts i key text stop := by
  unfold Frame.StaticWord.read Binding
  simp only [bind_result,Prod.exists,binder_iff,initializer_iff,←lineEnd_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨t,name,assign,rfl⟩,_,⟨n,value⟩,rfl,rfl,rfl⟩
    exact ⟨t,n,name,assign,rfl,value⟩
  · rintro ⟨t,n,name,assign,rfl,value⟩
    exact ⟨key,advance t,⟨t,name,assign,rfl⟩,text,⟨n,value⟩,rfl,rfl,rfl⟩

theorem otherwise_iff : Frame.StaticWord.otherwise path site prior = .ok b ↔ prior = some (!b) := by
  cases prior with
  | none => simp [Frame.StaticWord.otherwise,failAt]
  | some previous => cases previous <;> cases b <;> simp [Frame.StaticWord.otherwise]

end ViveProofs.Parser.Layout.Static
