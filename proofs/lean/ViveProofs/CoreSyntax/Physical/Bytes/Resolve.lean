-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Operands
import ViveProofs.CoreSyntax.Call.Supplied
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

inductive Regular (ls : List ByteFields) (rec_ : String → ByteFields.Receiver) (ln : Line) : Line → Prop
  | empty (words : ln.words = []) : Regular ls rec_ ln ln
  | mark (words : ln.words = [name]) (label : Label name) : Regular ls rec_ ln ln
  | operation (site : Position ln.words labels cmd args) (body : Operands ls rec_ cmd args out) :
      Regular ls rec_ ln (applyEdit ln labels cmd out)

private theorem at_site {ln : Line} (h : Position ln.words labels cmd args) :
    ByteFields.resolveText ls rec_ ln = (ByteFields.operands? ls rec_ cmd args).map (applyEdit ln labels cmd) := by
  generalize eq : ln.words = words at h
  cases h with
  | direct no =>
    simp only [ByteFields.resolveText,eq,label_iff,no,↓reduceIte,pure_bind]
    cases ByteFields.operands? ls rec_ cmd args with
    | error _ => rfl
    | ok edit => cases edit <;> rfl
  | labeled yes =>
    simp only [ByteFields.resolveText,eq,label_iff,yes,↓reduceIte,pure_bind]
    cases ByteFields.operands? ls rec_ cmd args with
    | error _ => rfl
    | ok edit => cases edit <;> rfl

theorem Regular.read (h : Regular ls rec_ ln result) : ByteFields.resolveText ls rec_ ln = .ok result := by
  cases h with
  | empty eq => simp [ByteFields.resolveText,eq]; rfl
  | mark eq label => simp [ByteFields.resolveText,eq,label_iff,label]; rfl
  | operation site edit => rw [at_site site,operands_iff.mpr edit]; rfl

private theorem resolve_at (read : ByteFields.resolveText ls rec_ ln = .ok out)
    (site : Position ln.words labels cmd args) : Regular ls rec_ ln out := by
  rw [at_site site] at read
  cases h : ByteFields.operands? ls rec_ cmd args <;> simp [h,Except.map] at read
  subst out
  exact .operation site (operands_iff.mp h)

theorem regular_iff : ByteFields.resolveText ls rec_ ln = .ok out ↔ Regular ls rec_ ln out := by
  refine ⟨fun h => ?_,Regular.read⟩
  cases words : ln.words with
  | nil =>
    have form : Regular ls rec_ ln ln := .empty words
    cases Except.ok.inj (form.read.symm.trans h)
    exact form
  | cons first rest =>
    by_cases tag : Label first
    · cases rest with
      | nil =>
        have form : Regular ls rec_ ln ln := .mark words tag
        cases Except.ok.inj (form.read.symm.trans h)
        exact form
      | cons _ _ => exact resolve_at h (words.symm ▸ Position.labeled tag)
    · exact resolve_at h (words.symm ▸ Position.direct tag)

theorem Regular.metadata (h : Regular ls rec_ ln result) : {result with content := ln.content} = ln := by
  cases h with
  | empty | mark => rfl
  | @operation labels cmd args out site body => cases out <;> rfl

theorem Position.statement (p : Position ws labels cmd args) : (Vive.Source.statement ws).2 = cmd :: args := by
  cases p <;> simp_all [Vive.Source.statement,label_iff]

def Resolve (ls : List ByteFields) (record : String → ByteFields.Receiver) (ln out : Line) :=
  match ln.content with
  | .supplied c => ∃ xs, Types.Each (Extent ls record) c.args xs ∧ out = {ln with content := .supplied {c with args := xs}}
  | _ => Regular ls record ln out

theorem resolve_iff : ByteFields.resolveLine ls rec_ ln = .ok out ↔ Resolve ls rec_ ln out := by
  unfold ByteFields.resolveLine Resolve
  cases ln.content with
  | supplied c =>
    dsimp only
    rw [Header.bind_iff]
    simp only [extents_iff,pure,Except.pure,Except.ok.injEq]
    simp [eq_comm]
  | _ => exact regular_iff

theorem Resolve.read (h : Resolve ls rec_ ln result) : ByteFields.resolveLine ls rec_ ln = .ok result :=
  resolve_iff.mpr h

theorem Resolve.metadata (h : Resolve ls rec_ ln result) : {result with content := ln.content} = ln := by
  unfold Resolve at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h; rfl
  · exact h.metadata

theorem Resolve.operation (no : ¬Call.Direct cmd) (site : Position ln.words labels cmd args)
    (body : Operands ls rec_ cmd args out) : Resolve ls rec_ ln (applyEdit ln labels cmd out) := by
  unfold Resolve
  cases h : ln.content with
  | supplied c =>
    have eq := site.statement
    simp only [Line.words,h,Vive.Source.Instruction.words,Call.Supplied.statement,Call.Supplied.body] at eq
    exact (no ((List.cons.inj eq).1 ▸ Call.Supplied.direct c.mode)).elim
  | _ => exact .operation site body

theorem read_field (h : declarations ms = .ok out) (src : Source ms l) (field : f ∈ l.fields)
    (site : Position (ln : Line).words labels "bytes.read" (dst::view::(l.name ++ "." ++ f.name)::tail))
    (plain : ¬Needed (dst::view::tail)) (edges : tail.head?.any actual = false) :
    ByteFields.resolveLine out.byteLayouts rec_ ln = .ok (updated ln labels "bytes.read" (dst::view::(atOffset f ++ tail))) :=
  (Resolve.operation (fun h => h.different _ (by decide) (by decide) rfl) site ((collection h).read_operands ((member_iff h).mpr src) field plain edges)).read

theorem write_field (h : declarations ms = .ok out) (src : Source ms l) (field : f ∈ l.fields)
    (site : Position (ln : Line).words labels "bytes.write" (view::(l.name ++ "." ++ f.name)::tail))
    (plain : ¬Needed (view::tail)) (edges : tail.tail.head?.any actual = false) :
    ByteFields.resolveLine out.byteLayouts rec_ ln = .ok (updated ln labels "bytes.write" (view::(atOffset f ++ tail))) :=
  (Resolve.operation (fun h => h.different _ (by decide) (by decide) rfl) site ((collection h).write_operands ((member_iff h).mpr src) field plain edges)).read

theorem set_extent (h : declarations ms = .ok out) (src : Source ms l)
    (site : Position (ln : Line).words labels "set" [dst,l.name ++ ".extent"]) (plain : rec_ l.name = .layout) :
    ByteFields.resolveLine out.byteLayouts rec_ ln = .ok (updated ln labels "set" [dst,toString l.extent]) :=
  (Resolve.operation (fun h => h.different _ (by decide) (by decide) rfl) site ((collection h).set_extent ((member_iff h).mpr src) plain)).read

end ViveProofs.CoreSyntax.Physical.Bytes
