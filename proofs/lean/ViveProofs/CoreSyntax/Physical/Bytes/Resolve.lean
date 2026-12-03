-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Operands
import ViveProofs.CoreSyntax.Physical.Bytes.Linked

/-! Expanding an instruction changes its content, retaining the
    optional leading label and all source and call metadata. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (Line ByteFields ByteField)
open Vive.Frontend (declarations)

def Label (s : String) := ∃ before, s.toList = before ++ [':']

private theorem label_iff : s.endsWith ":" ↔ Label s := Text.endsWith_iff s ":"

inductive Position : List String → List String → String → List String → Prop
  | direct (h : ¬Label cmd) : Position (cmd::args) [] cmd args
  | labeled (h : Label name) : Position (name::cmd::args) [name] cmd args

def updated (ln : Line) (labels : List String) (cmd : String) (args : List String) : Line :=
  {ln with content := labels ++ cmd :: args}

def applyEdit (ln : Line) (labels : List String) (cmd : String) : Option (List String) → Line
  | none => ln
  | some args => updated ln labels cmd args

inductive Resolve (ls : List ByteFields) (rec_ : String → Bool) (ln : Line) : Line → Prop
  | empty (words : ln.words = []) : Resolve ls rec_ ln ln
  | mark (words : ln.words = [name]) (label : Label name) : Resolve ls rec_ ln ln
  | operation (site : Position ln.words labels cmd args) (body : Operands ls rec_ cmd args out) :
      Resolve ls rec_ ln (applyEdit ln labels cmd out)

private theorem at_site {ln : Line} (h : Position ln.words labels cmd args) :
    ByteFields.resolveLine ls rec_ ln = (ByteFields.operands? ls rec_ cmd args).map (applyEdit ln labels cmd) := by
  generalize eq : ln.words = words at h
  cases h with
  | direct no =>
    simp only [ByteFields.resolveLine,eq,label_iff,no,↓reduceIte,pure_bind]
    cases ByteFields.operands? ls rec_ cmd args with
    | error _ => rfl
    | ok edit => cases edit <;> rfl
  | labeled yes =>
    simp only [ByteFields.resolveLine,eq,label_iff,yes,↓reduceIte,pure_bind]
    cases ByteFields.operands? ls rec_ cmd args with
    | error _ => rfl
    | ok edit => cases edit <;> rfl

theorem Resolve.read (h : Resolve ls rec_ ln result) : ByteFields.resolveLine ls rec_ ln = .ok result := by
  cases h with
  | empty eq => simp [ByteFields.resolveLine,eq]; rfl
  | mark eq label => simp [ByteFields.resolveLine,eq,label_iff,label]; rfl
  | operation site edit => rw [at_site site,operands_iff.mpr edit]; rfl

private theorem resolve_at (read : ByteFields.resolveLine ls rec_ ln = .ok out)
    (site : Position ln.words labels cmd args) : Resolve ls rec_ ln out := by
  rw [at_site site] at read
  cases h : ByteFields.operands? ls rec_ cmd args <;> simp [h,Except.map] at read
  subst out
  exact .operation site (operands_iff.mp h)

theorem resolve_iff : ByteFields.resolveLine ls rec_ ln = .ok out ↔ Resolve ls rec_ ln out := by
  refine ⟨fun h => ?_,Resolve.read⟩
  cases words : ln.words with
  | nil =>
    have form : Resolve ls rec_ ln ln := .empty words
    cases Except.ok.inj (form.read.symm.trans h)
    exact form
  | cons first rest =>
    by_cases tag : Label first
    · cases rest with
      | nil =>
        have form : Resolve ls rec_ ln ln := .mark words tag
        cases Except.ok.inj (form.read.symm.trans h)
        exact form
      | cons _ _ => exact resolve_at h (words.symm ▸ Position.labeled tag)
    · exact resolve_at h (words.symm ▸ Position.direct tag)

theorem Resolve.metadata (h : Resolve ls rec_ ln result) : {result with content := ln.content} = ln := by
  cases h with
  | empty | mark => rfl
  | @operation labels cmd args out site body => cases out <;> rfl

theorem read_field (h : declarations ms = .ok out) (src : Source ms l) (field : f ∈ l.fields)
    (site : Position (ln : Line).words labels "bytes.read" (dst::view::(l.name ++ "." ++ f.name)::tail))
    (plain : ¬Needed (dst::view::tail)) :
    ByteFields.resolveLine out.byteLayouts rec_ ln = .ok (updated ln labels "bytes.read" (dst::view::(atOffset f ++ tail))) :=
  (Resolve.operation site ((collection h).read_operands ((member_iff h).mpr src) field plain)).read

theorem write_field (h : declarations ms = .ok out) (src : Source ms l) (field : f ∈ l.fields)
    (site : Position (ln : Line).words labels "bytes.write" (view::(l.name ++ "." ++ f.name)::tail))
    (plain : ¬Needed (view::tail)) :
    ByteFields.resolveLine out.byteLayouts rec_ ln = .ok (updated ln labels "bytes.write" (view::(atOffset f ++ tail))) :=
  (Resolve.operation site ((collection h).write_operands ((member_iff h).mpr src) field plain)).read

theorem set_extent (h : declarations ms = .ok out) (src : Source ms l)
    (site : Position (ln : Line).words labels "set" [dst,l.name ++ ".extent"]) (plain : rec_ l.name = false) :
    ByteFields.resolveLine out.byteLayouts rec_ ln = .ok (updated ln labels "set" [dst,toString l.extent]) :=
  (Resolve.operation site ((collection h).set_extent ((member_iff h).mpr src) plain)).read

end ViveProofs.CoreSyntax.Physical.Bytes
