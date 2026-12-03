-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Finish
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Payload

/-! Link the closing declaration step to both emitted workers. An
    admitted pair contains the source payload and precisely its
    cumulative endpoints, with the corresponding width bounds. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Source (Declaration)
open Vive.Core (WordTable WordWidth)
open Vive.Frontend (declarations locatedLine)
open Header (Name)

private theorem exactArgs (t : Tag words as_) (u : Tag words bs) : as_ = bs := by
  rcases t with rfl | rfl <;> rcases u with h | h <;> simp_all

private theorem unique (a : spelling w = spelling wd) : w = wd := by
  cases w <;> cases wd <;> simp_all [spelling]

private theorem typed (src : Typed path d p) (known : HeaderForm d.header.words n w) :
    Declared n path (locatedLine path d.header).location d.isPrivate w (body path d).toList p := by
  obtain ⟨_,_,form,h⟩ := src
  have ⟨e,l⟩ := List.cons.inj (exactArgs form.1 known.1)
  have eq := unique (List.cons.inj l).1
  rwa [e,eq] at h

theorem title_form (valid : Name n) : HeaderForm (title d n w).words n w := by
  refine ⟨?_,valid⟩
  change Tag (start d.isPrivate n w) _
  cases d.isPrivate
  · exact .inl rfl
  · exact .inr rfl

private theorem first (src : Has d n wd idx iw) (ok : Vive.Source.Blocks.finishBlock m d = .ok unit) :
    primary d n wd ∈ unit.declarations.toList := by
  unfold Vive.Source.Blocks.finishBlock at ok
  rw [src.arguments] at ok
  obtain ⟨_,_,made⟩ := Header.bind_iff.mp ok
  cases made
  simp [primary,title,start,visible]

def made (path : String) (d : Declaration) (n : String) (wd : WordWidth) (vals : List UInt64) :=
  WordTable.worker n path (locatedLine path d.header).location d.isPrivate ⟨wd,vals.toArray⟩

def Published (path : String) (d : Declaration) (n : String) (wd : WordWidth) (idx : String) (iw : WordWidth)
    (procs : List Vive.Core.Proc) :=
  ∃ xs, Payload wd d xs ∧ FitsIndex iw xs ∧
    made path (primary d n wd) n wd xs.flatten ∈ procs ∧
    made path (index d idx iw xs) idx iw (encoded xs) ∈ procs

theorem published (h : Has d name wd idx iw) (plain : d.procedure = none)
    (finish : Vive.Source.Blocks.finishBlock prev d = .ok z) (accepted : declarations ms = .ok out)
    (mem : unit ∈ ms) (retained : ∀ x ∈ z.declarations.toList, x ∈ unit.declarations.toList) :
    Published (unit.file.getD "") d name wd idx iw out.program.procs := by
  let path := unit.file.getD ""
  let a := primary d name wd
  have header : HeaderForm a.header.words name wd := title_form h.2.1
  obtain ⟨p,m,found⟩ := linked accepted mem (retained _ (first h finish)) plain ⟨_,header.1⟩
  obtain ⟨data,read,e⟩ := typed found header
  have data_ : Contents ⟨wd,data⟩ (body path d).toList := read
  obtain ⟨xs,payload,content⟩ := payload_iff.mp data_
  let b := index d idx iw xs
  have last : b ∈ z.declarations.toList := by
    have same := Except.ok.inj (finish.symm.trans (finished h payload.1))
    simp [same,install,b]
  have iq : HeaderForm b.header.words idx iw := title_form h.2.2
  obtain ⟨q,m',qtyped⟩ := linked accepted mem (retained _ last) rfl ⟨_,iq.1⟩
  obtain ⟨words,check_,k⟩ := typed qtyped iq
  have sizes : Contents ⟨iw,words⟩ ((rows d xs).map (locatedLine path)) := by
    simpa [body,index,b] using check_
  obtain ⟨fits,actual⟩ := (contents_iff payload.1 payload.2.2).mp sizes
  refine ⟨xs,payload,fits,?_,?_⟩
  · rw [made,←content,Array.toArray_toList,←e]; exact m
  · rw [made,←actual,Array.toArray_toList,←k]; exact m'

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
