-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Geometry
import Vive.Compiler.Correspondence.Lexical.Slices

/-! A supplied primitive uses either its declared view or the interval
    selected by two evaluated endpoints. Its physical operand must
    support exactly the observations of that descriptor. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

inductive AccessPath where
  | whole
  | range (lo hi : Term)

namespace AccessPath

def kind (p : AccessPath) (op : Access) := match p with | .whole => op | .range .. => op.within

def arguments (p : AccessPath) (ts : Terms) := match p with | .whole => ts | .range x y => x::y::ts

def agrees (p : AccessPath) (v : Valuation) (base read : Borrow) :=
  ∀ op m ts, (p.kind op).apply base m (Terms.eval v (p.arguments ts)) = op.apply read m (Terms.eval v ts)

theorem projected {v : Valuation} {base : Borrow} {lo hi : Term}
    (sel : base.between (lo.eval v) (hi.eval v) = some child) (eq : child.Equivalent value) :
    agrees (.range lo hi) v base value := by
  intro op m ts
  simp only [kind,arguments,Terms.eval,List.map_cons,Access.apply,sel]
  exact eq.access op

def held (p : AccessPath) (s : State) (root : String) (src : Nat) (medium : Medium) :=
  ∀ {v slots width}, s.Valid v slots width → ∃ base observed, v.roots root = some base ∧
    observed.medium = medium ∧ liveAt slots src = .ok observed.encode ∧ p.agrees v base observed

def locate (p : AccessPath) (s : State) (root : String) (src : Nat) : Result {k // p.held s root src k} := do
  match p with
  | .whole =>
    let ⟨k,seen⟩ ← s.port root src
    return ⟨k,fun valid => by
      obtain ⟨d,eq,ty,loc⟩ := seen valid
      exact ⟨d,d,eq,ty,held_live loc,fun _ _ _ => rfl⟩⟩
  | .range lo hi =>
    if s.bank src matches .piece .. then
      let seen ← Subregion.present s root src lo hi
      return ⟨.bytes,fun valid => by
        obtain ⟨b,d,eq,piece,loc⟩ := seen.down valid
        obtain ⟨c,window_,same⟩ := piece.window
        refine ⟨_,.bytes d,eq,rfl,held_live loc,projected ?_ same⟩
        exact Borrow.between_iff.mpr ⟨piece.order,by simp [Borrow.slice,window_]⟩⟩
    let seen ← s.wordWindow root src lo hi
    return ⟨.words,fun valid => by
      obtain ⟨base,d,eq,ord,range_,loc⟩ := seen.down valid
      refine ⟨_,.words d,eq,rfl,held_live loc,projected ?_ .same⟩
      exact Borrow.between_iff.mpr ⟨ord,by simp [Borrow.slice,range_]⟩⟩

def expect (p : AccessPath) (s : State) (root : String) (src : Nat) (ty : Medium) :
    Result (PLift (p.held s root src ty)) := do
  let ⟨k,seen⟩ ← p.locate s root src
  if ok : k = ty then return ⟨ok ▸ seen⟩
  throw s!"wrong storage medium in '{root}'"

end AccessPath

end Vive.Compiler.Correspondence.Lexical
