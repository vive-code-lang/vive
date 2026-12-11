-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Nominal
import ViveProofs.Parser.Declarations.Names
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Operands.Calls

/-! Layout settings appear in representation, alignment, allocator
    order. An anchor on an unmarked declaration makes the variant
    sealed and other declarations private. -/
namespace ViveProofs.Parser.Frames.Nominals
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame
open Operands (Operand operand_iff)
open Declarations (Series manyWhile_iff)

def Setting (kw : String) (s : Cursor) (words : List String) (t : Cursor) :=
  if (token s).text = kw then words = [kw,(token (advance s)).text] ∧ t = advance (advance s)
  else words = [] ∧ t = s

theorem setting_iff : Reads (Nominal.setting kw) s words t ↔ Setting kw s words t := by
  unfold Setting
  split <;> simp_all [Nominal.setting,accept_bind,eq_comm,and_comm]

theorem Setting.span (h : Setting kw s words t) : Span s t := by
  unfold Setting at h
  split at h <;> rw [h.2]
  · exact Span.advance.trans .advance
  · exact .refl

inductive Allocator (s : Cursor) : List String → Cursor → Prop
  | omitted (no : (token s).text ≠ "allocator") : Allocator s [] s
  | names (kw : (token s).text = "allocator") (abi : (token (advance s)).text = "c")
      (first : LocatedName (advance (advance s)) make u) (last : LocatedName u free t) :
      Allocator s ["allocator","c",make.text,free.text] t

theorem allocator_iff : Reads Nominal.allocator s words t ↔ Allocator s words t := by
  rw [Nominal.allocator,accept_bind]
  simp only [Bool.false_eq_true,↓reduceIte,pure_bind,true_and,reads_bind,reads_expect,locatedName_iff,reads_pure,and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro (⟨a,b,_,_,_,x,_,_,y,rfl,rfl⟩ | ⟨no,rfl,rfl⟩)
    · exact .names a b x y
    · exact .omitted no
  · intro h
    cases h with
    | names a b x y => exact .inl ⟨a,b,(),_,_,x,_,_,y,rfl,rfl⟩
    | omitted no => exact .inr ⟨no,rfl,rfl⟩

theorem Allocator.span (h : Allocator s words t) : Span s t := by
  cases h with
  | omitted => exact .refl
  | names _ _ x y => exact ((Span.advance.trans .advance).trans x.span).trans y.span

inductive Disposer (s : Cursor) : List String → Cursor → Prop
  | omitted (no : (token s).text ≠ "dispose") : Disposer s [] s
  | supplied (kw : (token s).text = "dispose") (abi : (token (advance s)).text = "c")
      (id : LocatedName (advance (advance s)) symbol t) : Disposer s ["dispose","c",symbol.text] t
  | worker (kw : (token s).text = "dispose") (via : (token (advance s)).text = "via")
      (id : LocatedName (advance (advance s)) symbol t) : Disposer s ["dispose","via",symbol.text] t
  | suppliedFP (kw : (token s).text = "dispose") (ef : (token (advance s)).text = "clobbers_fp")
      (abi : (token (advance (advance s))).text = "c")
      (id : LocatedName (advance (advance (advance s))) symbol t) : Disposer s ["dispose","clobbers_fp","c",symbol.text] t
  | workerFP (kw : (token s).text = "dispose") (ef : (token (advance s)).text = "clobbers_fp")
      (via : (token (advance (advance s))).text = "via")
      (id : LocatedName (advance (advance (advance s))) symbol t) : Disposer s ["dispose","clobbers_fp","via",symbol.text] t

theorem disposer_iff : Reads Nominal.disposer s words t ↔ Disposer s words t := by
  simp only [Nominal.disposer,accept_bind,Bool.false_eq_true,↓reduceIte,pure_bind,true_and]
  simp only [reads_bind,reads_expect,locatedName_iff,reads_pure,and_assoc,exists_and_left,exists_eq_left',
    List.cons_append,List.nil_append]
  constructor
  · rintro (⟨a,(⟨b,(⟨d,_,_,x,rfl,rfl⟩ | ⟨_,d,_,_,_,x,rfl,rfl⟩)⟩ |
                 ⟨_,(⟨d,_,_,x,rfl,rfl⟩ | ⟨_,d,_,_,_,x,rfl,rfl⟩)⟩)⟩ | ⟨no,rfl,rfl⟩)
    · exact .workerFP a b d x
    · exact .suppliedFP a b d x
    · exact .worker a d x
    · exact .supplied a d x
    · exact .omitted no
  · intro h
    cases h with
    | workerFP a b d x => exact .inl ⟨a,.inl ⟨b,.inl ⟨d,_,_,x,rfl,rfl⟩⟩⟩
    | suppliedFP a b d x => exact .inl ⟨a,.inl ⟨b,.inr ⟨by simp [d],d,(),_,_,x,rfl,rfl⟩⟩⟩
    | worker a d x => exact .inl ⟨a,.inr ⟨by simp [d],.inl ⟨d,_,_,x,rfl,rfl⟩⟩⟩
    | supplied a d x => exact .inl ⟨a,.inr ⟨by simp [d],.inr ⟨by simp [d],d,(),_,_,x,rfl,rfl⟩⟩⟩
    | omitted no => exact .inr ⟨no,rfl,rfl⟩

theorem Disposer.span (h : Disposer s words t) : Span s t := by
  cases h with
  | omitted => exact .refl
  | supplied _ _ id | worker _ _ id => exact (Span.advance.trans .advance).trans id.span
  | suppliedFP _ _ _ id | workerFP _ _ _ id => exact ((Span.advance.trans .advance).trans .advance).trans id.span

def marked (kind : String) (unmarked : Bool) (words : List String) :=
  if unmarked then (if kind == "variant" then "sealed" else "private") :: words else words

inductive Owner (kind : String) (unmarked : Bool) (words : List String) (s : Cursor) :
    List String → Cursor → Prop
  | ordinary (no : (token s).text ≠ "anchored") (other : (token s).text ≠ "paired") :
      Owner kind unmarked words s words s
  | anchor (kw : (token s).text = "anchored") (type_ : Operand ["via","derive","{"] (advance s) ty u)
      (via : Setting "via" u vs t) :
      Owner kind unmarked words s (marked kind unmarked words ++ ["anchored",ty] ++ vs) t
  | pair (kw : (token s).text = "paired") :
      Owner kind unmarked words s (words ++ ["paired",(token (advance s)).text,(token (advance (advance s))).text])
        (advance (advance (advance s)))

theorem owner_iff : Reads (Nominal.ownership kind unmarked words) s result t ↔ Owner kind unmarked words s result t := by
  rw [Nominal.ownership,accept_bind]
  simp only [Bool.false_eq_true,↓reduceIte,pure_bind,accept_bind]
  simp only [reads_bind,reads_pure,operand_iff,reads_take,setting_iff,and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro (⟨kw,_,_,ty,_,_,vs,rfl,rfl⟩ | ⟨no,⟨kw,rfl,rfl⟩ | ⟨other,rfl,rfl⟩⟩)
    · exact .anchor kw ty vs
    · exact .pair kw
    · exact .ordinary no other
  · intro h
    cases h with
    | anchor kw ty vs => exact .inl ⟨kw,_,_,ty,_,_,vs,rfl,rfl⟩
    | pair kw => exact .inr ⟨by simp [kw],.inl ⟨kw,rfl,rfl⟩⟩
    | ordinary no other => exact .inr ⟨no,.inr ⟨other,rfl,rfl⟩⟩

theorem Owner.span (h : Owner kind unmarked words s result t) : Span s t := by
  cases h with
  | ordinary => exact .refl
  | anchor _ ty vs => exact (Span.advance.trans ty.span).trans vs.span
  | pair => exact (Span.advance.trans .advance).trans .advance

def Settings (kind name : String) (modifier : List String) (s : Cursor) (words : List String) (t : Cursor) :=
  ∃ rep u, Setting "repr" s rep u ∧ ∃ alignment v, Setting "align" u alignment v ∧
    ∃ alloc w, Allocator v alloc w ∧ ∃ disp x, Disposer w disp x ∧
      Owner kind modifier.isEmpty (modifier ++ [kind,name] ++ rep ++ alignment ++ alloc ++ disp) x words t

theorem settings_iff : Reads (Nominal.settings kind name modifier) s result t ↔ Settings kind name modifier s result t := by
  simp [Settings,Nominal.settings,setting_iff,allocator_iff,disposer_iff,owner_iff]

theorem Settings.span (h : Settings kind name modifier s words t) : Span s t := by
  obtain ⟨_,_,rep,_,_,alignment,_,_,alloc,_,_,disp,owner⟩ := h
  exact (((rep.span.trans alignment.span).trans alloc.span).trans disp.span).trans owner.span

def DeriveSpec (name : String) (s : Cursor) (word : String) (t : Cursor) :=
  if name = "zero" ∧ (token s).text = "(" then
    ∃ fields u, Operand [")"] (advance s) fields u ∧ (token u).text = ")" ∧
      "zero(" ++ fields ++ ")" = word ∧ advance u = t
  else name = word ∧ s = t

private theorem spec_iff : Reads (Nominal.deriveSpec name) s word t ↔ DeriveSpec name s word t := by
  by_cases zero : name = "zero"
  · by_cases parens : (token s).text = "(" <;>
      simp [Nominal.deriveSpec,DeriveSpec,zero,parens,accept_bind,operand_iff,and_assoc,and_comm,exists_and_left]
  · simp [Nominal.deriveSpec,DeriveSpec,zero]

theorem DeriveSpec.span (h : DeriveSpec name s word t) : Span s t := by
  unfold DeriveSpec at h
  split at h
  · obtain ⟨_,_,fields,_,_,rfl⟩ := h
    exact (Span.advance.trans fields.span).trans .advance
  · exact h.2 ▸ .refl

def DeriveName (s : Cursor) (word : String) (t : Cursor) :=
  ∃ n u, LocatedName s n u ∧ ∃ v, DeriveSpec n.text u word v ∧ t = if (token v).text = "," then advance v else v

private theorem derive_iff : Reads Nominal.deriveName s word t ↔ DeriveName s word t := by
  simp only [Nominal.deriveName,DeriveName,accept_bind,reads_pure,reads_bind,locatedName_iff,spec_iff]
  refine exists_congr fun n => exists_congr fun u => and_congr_right fun _ => ?_
  rw [exists_comm]
  refine exists_congr fun v => ?_
  split <;> simp_all [eq_comm,and_comm,and_assoc]

theorem DeriveName.span (h : DeriveName s word t) : Span s t := by
  obtain ⟨_,_,n,_,spec,rfl⟩ := h
  split
  · exact (n.span.trans spec.span).trans .advance
  · exact n.span.trans spec.span

inductive Derives (s : Cursor) : List String → Cursor → Prop
  | absent (no : (token s).text ≠ "derive") : Derives s [] s
  | traits (kw : (token s).text = "derive")
      (names : Series (fun c => (token c).text ≠ "{") DeriveName (advance s) xs t) : Derives s ("derive" :: xs) t

theorem derives_iff : Reads Nominal.derives s result t ↔ Derives s result t := by
  simp [Nominal.derives,accept_bind,manyWhile_iff derive_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,_,names,rfl⟩)
    · exact .absent no
    · exact .traits kw names
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | @traits xs _ kw names => exact .inr ⟨kw,xs.toArray,by simpa using names,by simp⟩

theorem Derives.span (h : Derives s xs t) : Span s t := by
  cases h with
  | absent => exact .refl
  | traits _ names => exact Span.advance.trans (names.span (fun n => n.span))

end ViveProofs.Parser.Frames.Nominals
