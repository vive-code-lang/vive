-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Spellings
import ViveProofs.Parser.Layout.Lines
import ViveProofs.Parser.Family.Parameters

/-! A local constant reads its entire logical initializer line.
    The following sibling starts the scope of the selected digits or member name. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (binder lineEnd)

def Line (ts : Array Token) (n start stop : Nat) :=
  Span ts (fun i => ts[i]!.text != "<eof>") n 0 start stop

theorem lineEnd_iff : lineEnd ts n i = last ↔ Line ts n i last := by
  have run : Line ts n i (lineEnd ts n i) := scannedSpan ts n _ i
  exact ⟨fun eq => eq ▸ run,run.unique⟩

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
  have := run.forward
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
