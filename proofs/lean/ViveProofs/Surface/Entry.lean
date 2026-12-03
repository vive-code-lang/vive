-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Entry
import Vive.Core.Reference.Typing.Code
import ViveProofs.Surface.Frontend
import ViveProofs.Surface.RootSelection

/-! A local source root of a checked program retains its concrete entry
    header after specialization. A validated selection can consequently
    use the ordinary typing and execution rules. -/
namespace ViveProofs.Surface
open Vive.Core Reference.Typed

theorem RootSelection.entry_parameters (checked : check program = .ok p) (body : p.findProc? root = some q)
    (local_ : q.decl.nativeLeaf = none) (ran : Checked.prepareRoots p root = .ok (g,named))
    (picked : g.findProc? root = some t) : t.decl.params = [] := by
  rw [RootSelection.cached_eq] at ran
  exact KeyLower.checked_entry_parameters checked body local_ ran picked

/-- Selection validation ensures a local body. Method arity and the
    original public header exclude a remaining abstract method declaration. -/
theorem Selected.concrete (s : Selected p src catalog root) (checked : check program = .ok p)
    (original : p.findProc? root = some q) (local_ : q.decl.nativeLeaf = none) :
    ∃ target, s.graph.procedure root = .ok target ∧
      (target.decl.params.isEmpty && !target.decl.isMethod && target.decl.nativeLeaf.isNone) := by
  have admitted := s.selection.local_
  cases h : s.graph.findProc? root with
  | none => rw [h] at admitted; contradiction
  | some v =>
    rw [h] at admitted
    have leaf : v.decl.nativeLeaf = none := by simpa using admitted
    have params := RootSelection.entry_parameters checked original local_ s.prepared h
    have ran := s.prepared
    rw [RootSelection.cached_eq] at ran
    have arity := (MethodArity.checked checked).selected ran
    have ordinary : v.decl.isMethod = false := by
      cases opt : v.decl.isMethod
      · rfl
      · have needs := arity v (findDecl?_member h).1 leaf opt
        simp [params] at needs
    exact ⟨v,by rw [Checked.procedure,h]; rfl,by simp [params,ordinary,leaf]⟩

end ViveProofs.Surface

