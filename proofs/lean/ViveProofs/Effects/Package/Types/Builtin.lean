-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve
import ViveProofs.Surface.Intrinsic
import ViveProofs.Effects.Package.Types.Binding

/-! A built-in type can use its short spelling or carry the exact
    source context in which the spelling denotes the built-in.
    This keeps a byte or word view distinct from a local nominal. -/
namespace ViveProofs.Effects.Package
open Vive.Surface (Token ParamMode Ty)
open Vive.Surface.Package
open Std (HashMap)

def Standard (m : Interface) (n : String) := n ∉ m.types ∧ n ∈ Surface.Intrinsic.names

theorem standard_iff (m : Interface) : m.builtin n ↔ Standard m n := by
  simp [Interface.builtin,Standard,Surface.Intrinsic.available,HashMap.mem_iff_contains]

theorem Standard.plain (h : Standard m n) : '.' ∉ n.toList := Surface.Intrinsic.unqualified h.2

theorem dotted (q n : String) : ¬Standard m (q ++ "." ++ n) := by
  intro yes
  apply yes.plain
  simp

inductive Intrinsic (s : Scope) (m : Interface) : String → Interface → String → Prop where
  | local_ (valid : Standard m n) : Intrinsic s m n m n
  | located (ordinary : ¬Standard m n) (root : '/' ∈ n.toList) (path : qualified n = some (k,label))
      (hit : s.modules[k]? = some owner) (valid : Standard owner label) : Intrinsic s m n owner label

theorem intrinsic_iff : s.builtin? m name = some (owner,label) ↔ Intrinsic s m name owner label := by
  constructor
  · intro ok
    unfold Scope.builtin? at ok
    by_cases valid : m.builtin name
    · rw [if_pos valid] at ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact .local_ ((standard_iff m).mp valid)
    by_cases path : name.contains '/'
    · simp only [if_neg valid,if_pos path,pure_bind] at ok
      cases split_ : qualified name with
      | none => simp [split_] at ok
      | some fields =>
        obtain ⟨k,n⟩ := fields
        cases found : s.modules[k]? with
        | none => simp [split_,found] at ok
        | some o =>
          by_cases std : o.builtin n
          · simp [split_,found,std] at ok
            obtain ⟨rfl,rfl⟩ := ok
            exact .located (mt (standard_iff m).mpr valid) ((Text.contains_iff ..).mp path) split_ found ((standard_iff o).mp std)
          · simp [split_,found,std] at ok
    · simp [valid,path] at ok
  · intro src
    cases src with
    | local_ h => simp [Scope.builtin?,(standard_iff _).mpr h]
    | located no raw fields dest typed =>
      have skip := mt (standard_iff _).mp no
      simp [Scope.builtin?,skip,(Text.contains_iff ..).mpr raw,fields,dest,(standard_iff _).mpr typed]

theorem Intrinsic.in_scope (kind : Intrinsic s m raw owner n) (coh : Coherent s) (local_ : Known s m) :
    Known s owner ∧ Standard owner n := by
  cases kind with
  | local_ given => exact ⟨local_,given⟩
  | located _ _ _ present valid =>
    rw [coh.origin _ _ present] at present
    exact ⟨present,valid⟩

theorem rebound (found : Known s owner) (h : Standard owner label) :
    ∃ next, Intrinsic s here (builtinSpelling here owner label) next label := by
  unfold builtinSpelling
  by_cases short : here.builtin label
  · rw [if_pos short]
    exact ⟨here,.local_ ((standard_iff _).mp short)⟩
  · rw [if_neg short]
    exact ⟨owner,.located (dotted _ _) (by simp [Interface.origin]) (joined h.plain) found h⟩

def Builtin (s : Scope) (m : Interface) (t : Token) := ∃ owner label, Intrinsic s m t.text owner label

theorem builtin_none {t : Token} : s.builtin? m t.text = none ↔ ¬Builtin s m t := by
  cases eq : s.builtin? m t.text with
  | none => simp [Builtin,←intrinsic_iff,eq]
  | some pair =>
    obtain ⟨owner,label⟩ := pair
    have yes : Builtin s m t := ⟨owner,label,intrinsic_iff.mp eq⟩
    simp [yes]

def BuiltinType (label : String) (mode : ParamMode) (ty : Ty) : Prop :=
  (label ∈ ["Bool","bool"] ∧ ty = .named "Bool") ∨
  (label ∈ ["Word","word"] ∧ ty = .named "Word") ∨
  (label ∈ Surface.Intrinsic.widths ∧ ty = .named label) ∨
  (label ∈ ["Bytes","bytes"] ∧ ((mode = .view ∧ ty = .view .bytes) ∨ (mode = .edit ∧ ty = .view .mutableBytes))) ∨
  (label ∈ ["Words","words"] ∧ mode = .view ∧ ty = .view .words)

theorem builtin_type_iff : builtinType? label mode = some ty ↔ BuiltinType label mode ty := by
  by_cases h : label ∈ Surface.Intrinsic.names
  · simp [Surface.Intrinsic.names,Surface.Intrinsic.integers,Surface.Intrinsic.widths] at h
    repeat' first | subst label | rcases h with h | h
    all_goals simp [builtinType?,BuiltinType,Surface.Intrinsic.widths,Vive.Surface.Intrinsic.lookup?,Vive.Surface.Intrinsic.boolean,
      Vive.Surface.Intrinsic.view?,Vive.Surface.Intrinsic.integer?,Vive.Core.IntRep.ofName?,Vive.Surface.Intrinsic.Binding.type,eq_comm]
    all_goals cases mode <;> simp [eq_comm]
  · have miss : Vive.Surface.Intrinsic.lookup? label = none := by
      cases read : Vive.Surface.Intrinsic.lookup? label
      · rfl
      exact (h (Surface.Intrinsic.available.mp (by rw [read]; rfl)).2).elim
    simp [Surface.Intrinsic.names,Surface.Intrinsic.integers] at h
    simp [builtinType?,BuiltinType,miss,h]

theorem Intrinsic.named (kind : Intrinsic s m raw owner n) (mode_ : BuiltinType n mode ty) : s.named m mode raw = .ok ty := by
  simp [Scope.named,intrinsic_iff.mpr kind,builtin_type_iff.mpr mode_]
  rfl

end ViveProofs.Effects.Package
