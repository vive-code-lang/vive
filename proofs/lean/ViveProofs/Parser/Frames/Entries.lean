-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Entry
import ViveProofs.Parser.Frames.Interfaces
import ViveProofs.Parser.Frames.Nominals
import ViveProofs.Parser.Headers.Exits
import ViveProofs.Parser.Layout.Origin
import ViveProofs.CoreSyntax.Header.Foreign

/-! Logical headers retain their original location and end before
    the body delimiter. The entry associates the declaration with the
    braced or expression body and the exits derived from its header. -/
namespace ViveProofs.Parser.Frames.Entries
open Vive.Surface
open Vive.Surface.Frame (Entry)
open Vive.Source (Declaration)

def inHeader (t _ : Token) := ![";","{","<eof>"].contains t.text

def tokens (marks : List String) (s : Cursor) (src : Array Token) (u : Cursor) :=
  ((marks.map (token s).toSite.token).toArray ++ src).push ((token u).toSite.token "<eof>")

def Header (file : Option String) (marks : List String) (s : Cursor) (h : Frame.Logical.Header) (u : Cursor) :=
  ∃ src : Array Token, TokenPrefix inHeader s src.toList u ∧
    Headers.Tokens s.path file (tokens marks s src u) s.frameHeaders.signatures s.frameHeaders.defaults "" h

theorem header_iff : Reads (Frame.logicalHeader file marks) s h u ↔ Header file marks s h u := by
  unfold Header tokens inHeader
  simp [Frame.logicalHeader,Headers.parseTokens_iff,takePrefix_iff,lift_iff,and_assoc,exists_and_left]

theorem Header.span (h : Header file marks s x t) : Span s t := by obtain ⟨_,src,_⟩ := h; exact src.span

def Tail (path : String) (h : Frame.Logical.Header) (s : Cursor) (body : Array Token) (t : Cursor) :=
  if h.expression.isEmpty then
    ∃ tokens, Body s tokens t ∧ ∃ assigned, Frame.Logical.AssignmentRules.braced path tokens = .ok assigned ∧
      ∃ ordered, Layout.ResultRules.Expansion assigned true ordered ∧
      ∃ bound, Frame.Logical.InputGroup.bind path h ordered true = .ok bound ∧
      Frame.Logical.normalizeBody path (Frame.Logical.markedInputs bound) = .ok body
  else
    (token s).text = ";" ∧ (∃ prepared, Layout.Prepared path {} h.codeNames (Layout.inlineBody h).toArray prepared h ∧
      prepared.tokens = body) ∧ advance s = t

theorem tail_iff : Reads (Frame.logicalBody path h) s body t ↔ Tail path h s body t := by
  unfold Tail Frame.logicalBody
  split <;> simp [body_iff,Layout.bind_result,Layout.expression_iff,Layout.ResultRules.expansion,lift_iff,and_assoc,exists_and_left]
  · constructor
    · rintro ⟨ts,_,read,assigned,a,o,r,b,bind,norm,rfl⟩; exact ⟨ts,read,assigned,a,o,r,b,bind,norm⟩
    · rintro ⟨ts,read,assigned,a,o,r,b,bind,norm⟩; exact ⟨ts,t,read,assigned,a,o,r,b,bind,norm,rfl⟩
  · intro _
    constructor
    · rintro ⟨v,body,done,eq⟩
      exact ⟨⟨v,body,eq⟩,done⟩
    · rintro ⟨⟨v,body,eq⟩,done⟩
      exact ⟨v,body,done,eq⟩

theorem Tail.span (h : Tail path hdr s body t) : Span s t := by
  unfold Tail at h
  split at h
  · obtain ⟨_,h,_⟩ := h; exact h.span
  · rw [←h.2.2]; exact .advance

inductive Logical (file : Option String) (marks : List String) (s : Cursor) : Entry → Cursor → Prop
  | provider (head : Header file marks s h u) (external_ : h.declaration.words.head? = some "foreign")
      (stop : (token u).text = ";") : Logical file marks s {declaration := h.declaration} (advance u)
  | procedure (head : Header file marks s h u) (local_ : h.declaration.words.head? ≠ some "foreign")
      (tail : Tail s.path h u body t) (exits : Headers.Exits h .checked "" out) :
      Logical file marks s {declaration := h.declaration,body := some ⟨{tokens := body},some out⟩} t

theorem logical_iff : Reads (Frame.logicalEntry file marks) s x t ↔ Logical file marks s x t := by
  simp [Frame.logicalEntry,Headers.exits_iff,header_iff,tail_iff,lift_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,head,(⟨ext,stop,rfl,rfl⟩ | ⟨local_,_,_,tail,_,exits,rfl,rfl⟩)⟩
    · exact .provider head ext stop
    · exact .procedure head local_ tail exits
  · intro h
    cases h with
    | provider head ext stop => exact ⟨_,_,head,.inl ⟨ext,stop,rfl,rfl⟩⟩
    | procedure head local_ tail exits => exact ⟨_,_,head,.inr ⟨local_,_,_,tail,_,exits,rfl,rfl⟩⟩

theorem Logical.span (h : Logical file marks s x t) : Span s t := by
  cases h with
  | provider head => exact head.span.trans .advance
  | procedure head _ tail => exact head.span.trans tail.span

inductive Directive (file : Option String) (marks : List String) (s : Cursor) : Entry → Cursor → Prop
  | raw (header : Directives.Directive file marks s d t) (plain : d.words.head? ≠ some "foreign") :
      Directive file marks s {declaration := d} t
  | foreign (header : Directives.Directive file marks s d t) (marker : d.words.head? = some "foreign")
      (valid : CoreSyntax.Header.Foreign d.words binding) :
      Directive file marks s {declaration := {d with procedure := some binding.procedure}} t

theorem directive_iff : Reads (Frame.directiveEntry file marks) s x t ↔ Directive file marks s x t := by
  simp [Frame.directiveEntry,Directives.declaration_iff,reads_ite,lift_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,head,(⟨ext,_,valid,rfl,rfl⟩ | ⟨plain,rfl,rfl⟩)⟩
    · exact .foreign head ext ((CoreSyntax.Header.foreignBinding_iff head.raw).mp valid)
    · exact .raw head plain
  · intro h
    cases h with
    | raw head plain => exact ⟨_,_,head,.inr ⟨plain,rfl,rfl⟩⟩
    | foreign head ext valid => exact ⟨_,_,head,.inl ⟨ext,_,(CoreSyntax.Header.foreignBinding_iff head.raw).mpr valid,rfl,rfl⟩⟩

theorem Directive.span (h : Directive file marks s x t) : Span s t := by
  cases h with
  | raw head => exact head.span
  | foreign head => exact head.span

end ViveProofs.Parser.Frames.Entries
