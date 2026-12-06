-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Call
import ViveProofs.Parser.Family.Block.Capture

/-! Character-level syntax for a definition header or a use. The
    closing parenthesis or brace consumes the last ordinary token of the
    complete mixed scan of the physical line. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (readLine header application)

namespace Declared

def Document (syntax_ : Reading α) (path row : String) (lineNum : Nat) (x : α) :=
  ∃ ts, Scanned path row lineNum ts ∧ Whole syntax_ path ts x

theorem readLine_closed {p : Parse α} {spec : Reading α}
    (read : ∀ {s x t}, Reads p s x t ↔ spec s x t)
    (end_ : ∀ {s t}, spec s v t → Span s t ∧ ClosedAt t) :
    readLine p path row lineNum = .ok v ↔ Document spec path row lineNum v := by
  unfold readLine
  constructor
  · intro valid
    cases got : lexFrame path row lineNum with
    | error => simp [got,bind,Except.bind] at valid
    | ok ts =>
      have scanned := scanned_iff.mp got
      refine ⟨ts,scanned,(whole_closed read end_ scanned.terminal).mp ?_⟩
      cases call : Pass.finish (p <* expect "<eof>") {path,tokens:=ts} with
      | error => simp [got,call,bind,Except.bind] at valid
      | ok pair =>
        obtain ⟨x,t⟩ := pair
        simp [got,call,bind,Except.bind,pure,Except.pure] at valid
        subst v
        exact ⟨t,rfl⟩
  · rintro ⟨ts,scan,whole⟩
    obtain ⟨_,run⟩ := (whole_closed read end_ scan.terminal).mpr whole
    simp [scanned_iff.mpr scan,run,bind,Except.bind,pure,Except.pure]

theorem readLine_iff {p : Parse α} {spec : Reading α}
    (read : ∀ {s x t}, Reads p s x t ↔ spec s x t)
    (end_ : ∀ {s t}, spec s v t → Span s t ∧ Closing delimiter t) (plain : delimiter ≠ "<eof>") :
    readLine p path row lineNum = .ok v ↔ Document spec path row lineNum v :=
  readLine_closed read (fun h => ⟨(end_ h).1,delimiter,(end_ h).2,plain⟩)

theorem header_iff : readLine (header stmts) path row lineNum = .ok pair ↔ Document (Signature stmts) path row lineNum pair :=
  readLine_iff signature_iff Signature.closes (by decide)

theorem definition_read : readLine (Frame.DeclarationFamily.definition kind) path row n = .ok out ↔
    Document (Definition kind) path row n out :=
  readLine_iff definition_iff Definition.closes (by split <;> decide)

theorem application_iff : application path row lineNum fs stmts = .ok out ↔ Document (UseSpec fs stmts) path row lineNum out :=
  readLine_iff call_iff UseSpec.closes (by decide)

theorem Document.distinct (h : Document (Signature statements) path row lineNum pair) : pair.2.toList.Nodup := by
  obtain ⟨_,_,_,sig,_⟩ := h
  exact sig.distinct

theorem Document.resolves (h : Document (UseSpec fs statements) path row lineNum out) :
    fs[out.name]? = some out.family ∧ out.family.statements = statements := by
  obtain ⟨_,_,_,⟨_,_,lookup,tag,_⟩,_⟩ := h
  exact ⟨lookup,tag⟩

def origin (r : Frame.ExpandedRow) := if r.origin.fragment.isSome then some r.origin else none

theorem invocation_iff : Frame.DeclarationFamily.invoke path r fs = .ok u ↔
    Document (Application (origin r) fs true) path r.text r.origin.number u :=
  readLine_iff call_under Application.closes (by decide)

theorem Document.unmarked (h : Document (Application source fs statements) path row n u) :
    Document (UseSpec fs statements) path row n {u with keys:=[]} := by
  obtain ⟨ts,scan,t,parsed,stop⟩ := h
  exact ⟨ts,scan,t,parsed.unmarked,stop⟩

end Declared

end ViveProofs.Parser.Family
