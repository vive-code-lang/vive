-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Parts

/-! Each segment carries its exact source text. A diagnostic
    identifies the braced name and its scalar offset in the input. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (failAt Site)
open Diagnostics.Substitution (Segment)
open Std (HashMap)

namespace Assembly

inductive Atom (env : HashMap String String) : Segment → Prop
  | raw (c : Char) : Atom env ⟨[c],none⟩
  | replaced (name : Grammar.Lexical.Name n) (value : Bound env n v) : Atom env ⟨braces n,some v⟩

theorem Parts.source (h : Parts staged path line env col raw (.ok segs)) :
    segs.flatMap Segment.original = raw ∧ ∀ seg ∈ segs, Atom env seg := by
  generalize eq : Except.ok segs = res at h
  induction h generalizing segs with
  | end_ => cases eq; simp
  | invalid _ _ _ => contradiction
  | @literal _ _ _ tail _ _ ih =>
    cases tail with
    | error => contradiction
    | ok rest =>
      have ⟨span,all⟩ := ih rfl
      cases eq
      exact ⟨by simp [span],List.forall_mem_cons.mpr ⟨.raw _,all⟩⟩
  | @parameter _ _ _ _ _ tail hole arg _ ih =>
    cases tail with
    | error => contradiction
    | ok rest =>
      have ⟨span,all⟩ := ih rfl
      cases eq
      exact ⟨by simp [span,hole.2],List.forall_mem_cons.mpr ⟨.replaced hole.1 arg,all⟩⟩

def Refusal (path : String) (line : Nat) (env : HashMap String String) (col : Nat) (src : List Char) (err : String) :=
  ∃ before name tail detail, src = before ++ braces name ++ tail ∧ Grammar.Lexical.Name name ∧ Fault env name detail ∧
    failAt path (Site.atPosition line (col+before.length)) "S_SYNTAX" detail = (.error err : Except String Unit)

theorem Refusal.before (h : Refusal path line env (col+pre.length) raw err) : Refusal path line env col (pre++raw) err := by
  obtain ⟨before,name,rest,detail,rfl,valid,bad,fail⟩ := h
  exact ⟨pre++before,name,rest,detail,by simp,valid,bad,by simpa [Nat.add_assoc] using fail⟩

theorem Parts.refusal (h : Parts staged path line env col raw (.error err)) : Refusal path line env col raw err := by
  generalize eq : Except.error err = result at h
  induction h with
  | end_ => contradiction
  | invalid hole _ bad =>
    exact ⟨[],_,_,_,hole.2,hole.1,bad,by cases eq; rfl⟩
  | @literal c _ _ tail _ _ ih =>
    cases tail with
    | ok => contradiction
    | error _ => exact Refusal.before (pre:=[c]) (ih eq)
  | @parameter _ name _ _ _ tail hole _ _ ih =>
    cases tail with
    | ok => contradiction
    | error _ => rw [hole.2]; exact Refusal.before (pre:=braces name) (ih eq)

end Assembly

end ViveProofs.Parser.Family
