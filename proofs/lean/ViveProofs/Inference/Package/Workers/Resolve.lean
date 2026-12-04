-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve
import ViveProofs.Effects.Package.Names
import ViveProofs.Effects.Link.Claims
import ViveProofs.Text.Split

/-! A shared declaration receives its canonical package key. The
    lexical declaration reader excludes dotted labels and the
    file's private-name table excludes every shared member. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (linked linkContext qualified memberName unitNames Interface)
open Effects.Symbols (Simple)

open ViveProofs.Parser.Declarations in
theorem label (h : Document path text role m) (seen : d ∈ m.declarations) (value : d.value = .function f) :
    Simple d.name.text :=
  Effects.Link.value_labels h seen _ (by simp [namesOf,value,Vive.Surface.Parser.entries])

theorem unqualified (h : Simple name) : qualified name = none := by
  have same : name.splitOn "." = [name] := (Text.splitOn_one name '.').mpr ⟨rfl,h.2⟩
  simp [qualified,same]

def Shared (m : Interface) (n : String) := m.members.contains n ∨ m.schemes.contains n

abbrev NameMap := Std.HashMap String String

private theorem absent {xs : Array Decl} {f : Decl → NameMap → Id (ForInStep NameMap)} (k : String) (before : NameMap)
    (keep : ∀ x a, ∃ z, f x a = .yield z ∧ z[k]? = a[k]?) :
    (Id.run (forIn xs before f))[k]? = before[k]? := by
  rw [←Array.forIn_toList]
  generalize xs.toList = ds
  induction ds generalizing before with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨z,eq,still⟩ := keep d before
    rw [List.forIn_cons,eq]
    exact (ih z).trans still

theorem unit_absent (sel : Shared m n) : (unitNames m p u)[n]? = none := by
  unfold unitNames
  simp only [bind_pure]
  apply (absent n {} ?_).trans (by simp)
  intro d ns
  by_cases h : d.name.text = n
  · unfold Shared at sel
    rw [h]
    rcases sel with sel | sel <;> simp [sel] <;> split <;> exact ⟨ns,rfl,rfl⟩
  · repeat' first | split | exact ⟨_,rfl,by simp [Std.HashMap.getElem?_insert,h]⟩

private theorem aliases (ns : NameMap) (k : String) (xs : List (String × String)) (none_ : ∀ s, (k,s) ∉ xs) :
    (xs.foldl (fun ns p => ns.insert p.1 p.2) ns)[k]? = ns[k]? := by
  induction xs generalizing ns with
  | nil => rfl
  | cons x xs ih =>
    have ne : x.1 ≠ k := by intro e; exact none_ x.2 (by simp [←e])
    rw [List.foldl_cons,ih _ (fun t h => none_ _ (.tail _ h))]
    simp [Std.HashMap.getElem?_insert,ne]

theorem context_absent (sel : Shared m n) {calls : NameMap} (no : calls[n]? = none) :
    (linkContext s m p u calls).privateNames[n]? = none := by
  unfold linkContext
  rw [Std.HashMap.fold_eq_foldl_toList,aliases]
  · exact unit_absent sel
  · simp [Std.HashMap.mem_toList_iff_getElem?_eq_some,no]

theorem resolved_name {ctx : Vive.Surface.Package.Names} (simple : Simple n.text) (shared : Shared ctx.owner n.text)
    (no : ctx.privateNames[n.text]? = none) :
    ctx.resolve n = .ok {n with text := memberName ctx.owner.package ctx.owner.name n.text} := by
  let key := memberName ctx.owner.package ctx.owner.name n.text
  have ne : key ≠ n.text := by
    have lt : n.text.length < key.length := Effects.Package.member_length ..
    intro eq
    rw [eq] at lt
    omega
  have local_ : ctx.local n.text = key := by
    rcases shared with a|a <;> simp [Vive.Surface.Package.Names.local,no,a,Id.run,key] <;> rfl
  simp [Vive.Surface.Package.Names.resolve,no,local_,unqualified simple,ne]
  rfl

theorem linked_name (simple : Simple n.text) (shared : Shared m n.text) {calls : NameMap} (no : calls[n.text]? = none) :
    (linkContext s m p u calls).resolve n = .ok {n with text := memberName m.package m.name n.text} :=
  resolved_name simple shared (context_absent shared no)

end ViveProofs.Inference.Package.Workers
