-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Location
import Vive.Compiler.Correspondence.Lifetimes
import Vive.Compiler.Correspondence.Framed.Consumption

/-! A direct carrier holds a sequence or its descriptor. A field
    carrier may instead be a reference issued by projecting an
    enclosing value. Track that projection until the grant. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
open Frame.Order (Actual Performs Event)

structure Place where
  slot : Nat
  path : Core.PlacePath
  holder : Nat

theorem selection_stable {op : Op} {path : Core.PlacePath} (step : Performs g decl policy s op e ok t)
    (held : Frame.Homes.stable op i) : readPlace t i path = readPlace s i path := by
  have same : liveAt t i = liveAt s i := Frame.Lifetime.unchanged (key:=.reg i) step held
  rw [Custody.read_select,Custody.read_select,same]

namespace Place
variable {l : Place}

abbrev bare (l : Place) := l.slot = l.holder ∧ l.path = {}
abbrev issues (l : Place) (width : Nat) (op : Op) :=
  op = .borrow l.holder l.slot l.path ∧ l.holder < width ∧ Frame.Homes.stable op l.slot = true

def follow (l : Place) (width : Nat) (op : Op) (on_ : Bool) :=
  decide l.bare || decide (l.issues width op) || (on_ && Frame.Homes.stable op l.slot && Frame.Homes.stable op l.holder)

def Holds (l : Place) (s : Slots) :=
  l.bare ∨ ∃ v, readPlace s l.slot l.path = .ok v ∧ liveAt s l.holder = .ok (.reference v)

theorem Holds.material (h : l.Holds s) (val : liveAt s l.holder = .ok raw) :
    ∃ x, readPlace s l.slot l.path = .ok x ∧ (raw = x ∨ raw = .reference x) := by
  rcases h with ⟨same,path⟩|⟨v,selected,holder⟩
  · refine ⟨raw,?_,.inl rfl⟩
    rw [same,path,Custody.read_select,val]
    rfl
  · exact ⟨v,selected,.inr (Except.ok.inj (val.symm.trans holder))⟩

theorem Holds.next (step : Performs g decl policy s op e tag t) (prior : on_ = true → l.Holds s)
    (keep : l.follow s.size op on_ = true) : l.Holds t := by
  simp only [follow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at keep
  rcases keep with (same|⟨rfl,bound,held⟩)|⟨⟨used,base⟩,loan⟩
  · exact .inl same
  · obtain ⟨v,origin,take⟩ := Frame.Lifetime.Access.produces (kind:=.loan) rfl bound step
    exact .inr ⟨v,(selection_stable step held).trans origin,take⟩
  · rcases prior used with yes|⟨v,origin,take⟩
    · exact .inl yes
    · exact .inr ⟨v,(selection_stable step base).trans origin,(Frame.Lifetime.unchanged (key:=.reg l.holder) step loan).trans take⟩

end Place
end Vive.Compiler.Correspondence.Framed.Grants
