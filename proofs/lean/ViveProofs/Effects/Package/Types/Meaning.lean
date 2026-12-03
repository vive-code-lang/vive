-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types

/-! Semantic identity of a visible contract, including built-in
    views, named host types, public nominals and Result arms. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open Std (HashMap)

structure Visible (s : Scope) (owner : Interface) (d : Decl) : Prop where
  known : Known s owner
  declared : owner.types[d.name.text]? = some d
  public : d.isPublic
  plain : '.' ∉ d.name.text.toList
  ordinary : d.name.text ≠ "Bool"

theorem Visible.nominal (v : Visible s owner d) : ¬Standard owner d.name.text := by
  have has : d.name.text ∈ owner.types := by
    simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,v.declared]
  simp [Standard,v.ordinary,has]

theorem Visible.own (v : Visible s owner d) : ¬Intrinsic s owner d.name.text dec label := by
  have one : d.name.text.splitOn "." = [d.name.text] := (Text.splitOn_one _ '.').mpr ⟨rfl,v.plain⟩
  intro val
  cases val with
  | local_ h => exact v.nominal h
  | located _ _ path _ _ => simp [qualified,one] at path

theorem Visible.spelled (v : Visible s owner d) (coh : Coherent s) (local_ : Known s m) :
    ¬Intrinsic s m (spelling s m owner d) dec label := by
  unfold spelling
  by_cases same : owner.origin = m.origin
  · rw [if_pos same]
    have known := v.known
    unfold Known at known
    rw [same,local_] at known
    cases Option.some.inj known
    exact v.own
  rw [if_neg same]
  intro src
  cases src with
  | local_ raw => exact dotted _ _ raw
  | located _ _ fields found standard =>
    rw [joined v.plain] at fields
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj fields)
    have key_ := retained_owner (here := m) coh v.known
    rw [Scope.binding?,found] at key_
    cases Except.ok.inj key_
    exact v.nominal standard

inductive Atom (s : Scope) (m : Interface) (mode : ParamMode) (n : Token) : Ty → Prop where
  | builtin (src : Intrinsic s m n.text owner label) (type_ : BuiltinType label mode ty) : Atom s m mode n ty
  | nominal (ref : ¬Builtin s m n) (lookup : TypeLookup s m n.text (owner,d)) (decl : Visible s owner d) :
      Atom s m mode n (.named (memberName owner.package owner.name d.name.text))

theorem Atom.actual (src : Atom s m mode n ty) (coh : Coherent s) : s.named m mode n.text = .ok ty := by
  cases src with
  | builtin ref type_ => exact ref.named type_
  | nominal ordinary hit _ =>
    simp [Scope.named,builtin_none.mpr ordinary,(lookup_iff coh).mpr hit]; rfl

theorem Atom.rebase (src : Atom s from_ mode n ty) (coh : Coherent s) (sender : Known s from_) (receiver : Known s here) :
    ∃ t, Reference s here from_ n t ∧ Atom s here mode t ty := by
  cases src with
  | builtin ref role =>
    obtain ⟨t,_,written,typed,_⟩ := reexport_builtin (b := here) coh sender ref role
    exact ⟨t,(reference_iff coh).mp written,.builtin typed role⟩
  | @nominal owner d ordinary hit visible =>
    let t := {n with text := spelling s here owner d}
    have emitted : Reference s here from_ n t := .inr ⟨ordinary,owner,d,hit,rfl⟩
    have fresh : ¬Builtin s here t := by
      rintro ⟨_,_,std⟩
      exact visible.spelled coh receiver std
    have lookup := spelling_type coh receiver visible.known visible.declared visible.plain (fun _ => visible.public)
    exact ⟨t,emitted,.nominal fresh ((lookup_iff coh).mp lookup) visible⟩

inductive Meaning (s : Scope) (m : Interface) (mode : ParamMode) : TypeRef → Ty → Prop where
  | named (src : Atom s m mode n t) : Meaning s m mode (.named n) t
  | host : Meaning s m mode (.host n) (.host n.text)
  | result (yes : Atom s m mode x a) (no : Atom s m mode y b) : Meaning s m mode (.result x y) (.result a b)

theorem Meaning.actual (src : Meaning s m mode t ty) (coh : Coherent s) : s.resolveTy m t mode = .ok ty := by
  cases src with
  | named v => exact v.actual coh
  | host => rfl
  | result lhs rhs => simp [Scope.resolveTy,lhs.actual coh,rhs.actual coh]; rfl

theorem Meaning.rebase (src : Meaning s from_ mode n ty) (coh : Coherent s) (sender : Known s from_) (receiver : Known s here) :
    ∃ t, Rebased s here from_ n t ∧ Meaning s here mode t ty := by
  cases src with
  | named atom =>
    obtain ⟨_,written,kind⟩ := atom.rebase coh sender receiver
    exact ⟨_,.named written,.named kind⟩
  | host => exact ⟨_,.host,.host⟩
  | result a b =>
    obtain ⟨_,x,yes⟩ := a.rebase coh sender receiver
    obtain ⟨_,y,no⟩ := b.rebase coh sender receiver
    exact ⟨_,.result x y,.result yes no⟩

theorem Meaning.moved (src : Meaning s from_ mode t ty) (coh : Coherent s) (sender : Known s from_) (receiver : Known s here)
    (path : Rebased s here from_ t next) : Meaning s here mode next ty := by
  obtain ⟨_,written,typed⟩ := src.rebase coh sender receiver
  cases Except.ok.inj (((reexported_iff coh).mpr path).symm.trans ((reexported_iff coh).mpr written))
  exact typed

theorem preserved (src : Meaning s from_ mode t ty) (coh : Coherent s) (sender : Known s from_) (receiver : Known s here) :
    ∃ out, reexported s here from_ t = .ok out ∧ s.resolveTy from_ t mode = .ok ty ∧ s.resolveTy here out mode = .ok ty := by
  obtain ⟨_,step,next⟩ := src.rebase coh sender receiver
  exact ⟨_,(reexported_iff coh).mpr step,src.actual coh,next.actual coh⟩

end ViveProofs.Effects.Package.Types
