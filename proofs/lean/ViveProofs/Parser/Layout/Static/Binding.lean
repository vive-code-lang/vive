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

def LineValue (books : Frame.DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site)
    (start : Nat) (n : Frame.StaticWord.Constant) (stop : Nat) :=
  Line ts site.line start stop ∧ NamedValue books path (ts.extract start stop) site n

theorem atLine_iff :
    Frame.StaticWord.atLine books path ts site start = .ok (n,stop) ↔ LineValue books path ts site start n stop := by
  simp [Frame.StaticWord.atLine,bind_result,named_iff,LineValue,←lineEnd_iff,pure,Except.pure,and_assoc]
  constructor
  · rintro ⟨_,v,rfl,rfl⟩; exact ⟨rfl,v⟩
  · rintro ⟨rfl,v⟩; exact ⟨_,v,rfl,rfl⟩

/-- The optional keyword fixes the position of the name and its delimiter. -/
def BindingPrefix (path : String) (ts : Array Token) (i : Nat) (key : String) (u : Cursor) :=
  let long := ts[i+1]!.text = "let"
  ∃ t, Family.Binder true {path,tokens:=ts,pos:=if long then i+2 else i+1} key t ∧
    (token t).text = (if long then "=" else ":=") ∧ advance t = u

private theorem marked_iff : Pass.finish (Frame.Family.parameter true <* expect mark) s = .ok (key,u) ↔
    ∃ t, Family.Binder true s key t ∧ (token t).text = mark ∧ advance t = u := by
  rw [finish_iff]
  change Reads (Frame.Family.parameter true >>= fun x => expect mark >>= fun _ => pure x) s key u ↔ _
  simp [Family.binder_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,t,h,sep,next_,rfl⟩; exact ⟨t,h,sep,next_⟩
  · rintro ⟨t,h,sep,next_⟩; exact ⟨key,t,h,sep,next_,rfl⟩

theorem binder_iff : binder path ts i = .ok (key,u) ↔ BindingPrefix path ts i key u := by
  unfold binder Frame.FamilyDirective.bindingHead BindingPrefix
  by_cases long : ts[i+1]!.text = "let" <;> simp only [beq_iff_eq,long,↓reduceIte] <;> exact marked_iff

def Binding (books : Frame.DeclarationFamily.BookSource) (path : String) (ts : Array Token) (i : Nat) (key text : String) (stop : Nat) :=
  ∃ t, BindingPrefix path ts i key t ∧ Line ts ts[i]!.line t.pos stop ∧
    Initializer books path (ts.extract t.pos stop) ts[i]!.toSite text

theorem Binding.progress (h : Binding books path ts i key text stop) : i < stop := by
  obtain ⟨_,⟨t,name,_,rfl⟩,run,_⟩ := h
  have pos : (if ts[i+1]!.text = "let" then i+2 else i+1) < t.pos := name.span.2
  have last : t.pos+1 ≤ stop := run.forward
  split at pos <;> omega

theorem binding_iff : Frame.StaticWord.read books path ts i = .ok (key,text,stop) ↔ Binding books path ts i key text stop := by
  unfold Frame.StaticWord.read Binding
  simp only [bind_result,Prod.exists,binder_iff,initializer_iff,←lineEnd_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,t,name,_,value,rfl,rfl,rfl⟩
    exact ⟨t,name,rfl,value⟩
  · rintro ⟨t,name,rfl,value⟩
    exact ⟨key,t,name,text,value,rfl,rfl,rfl⟩

theorem otherwise_iff : Frame.StaticWord.otherwise path site prior = .ok b ↔ prior = some (!b) := by
  cases prior with
  | none => simp [Frame.StaticWord.otherwise,failAt]
  | some previous => cases previous <;> cases b <;> simp [Frame.StaticWord.otherwise]

end ViveProofs.Parser.Layout.Static
