-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Members
import ViveProofs.Grammar.ByteLiterals

namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (initializer)
open Vive.Core.Result (bind_ok)

private theorem first (xs : List (String × Nat)) (n : Nat) :
    (xs.foldr (fun row names => names.insert row.2 row.1) ({} : Std.HashMap Nat String))[n]? =
      (xs.find? (·.2 == n)).map Prod.fst := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    by_cases hit : x.2 = n <;> simp [Std.HashMap.getElem?_insert,hit,ih]

/-- The lazy index implements a first-match search even for repeated tags. -/
theorem spelling_eq (g : Frame.CodeGroup) (parse : s.toNat? = some n) :
    g.spelling? s = (g.members[n]?.filter (·.2 == n) <|> g.members.find? (·.2 == n)).map Prod.fst := by
  unfold Frame.CodeGroup.spelling?
  simp only [parse,bind,Option.some_bind,g.byValue.get.property,Frame.CodeGroup.namesByValue,
    ←Array.foldr_toList,first,Array.find?_toList]
  cases g.members[n]?.filter (·.2 == n) <;> rfl

private theorem spellingMember (g : Frame.CodeGroup) (parse : text.toNat? = some n)
    (got : g.spelling? text = some s) : (s,n) ∈ g.members.toList := by
  rw [spelling_eq g parse] at got
  have got := Option.map_eq_some.mp got
  obtain ⟨⟨a,b⟩,chosen,rfl⟩ := got
  cases h : g.members[n]?.filter (·.2 == n) with
  | none =>
    simp only [h,Option.none_orElse] at chosen
    have eq := Array.find?_some chosen
    simp only [beq_iff_eq] at eq
    subst b
    exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some chosen)
  | some x =>
    simp [h] at chosen
    subst x
    simp [Option.filter] at h
    split at h <;> try contradiction
    rename_i entry hit
    split at h <;> try contradiction
    cases Option.some.inj h
    rename_i correct
    cases correct
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)

/-- For validated code families the spelling lookup is the inverse of the
    name dictionary, including sparse and explicitly decreasing assignments. -/
theorem spelling_iff (g : Frame.CodeGroup) (known : Codes.Indexed g.byName g.members.toList)
    (parse : text.toNat? = some n) :
    g.spelling? text = some s ↔ g.byName[s]? = some n := by
  rw [known.get]
  refine ⟨spellingMember g parse, fun mem => ?_⟩
  cases h : g.spelling? text with
  | none =>
    rw [spelling_eq g parse] at h
    cases direct : g.members[n]?.filter (·.2 == n) <;> simp [direct] at h
    exact (h s n (Array.mem_toList_iff.mp mem) rfl).elim
  | some name =>
    have found := spellingMember g parse h
    have unique := List.pairwise_map.mp known.legal.values
    let same := fun (x y : String × Nat) => x.2 = y.2 → x.1 = y.1
    have forward : g.members.toList.Pairwise same := unique.imp fun ne eq => (ne eq).elim
    have back : g.members.toList.Pairwise (flip same) := unique.imp fun ne eq => (ne eq.symm).elim
    exact congrArg some (List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) forward back found mem rfl)

/-- Static initializers supply a checked byte literal or a scalar. -/
def Initializer (books : Frame.StaticWord.Scope) (path : String) (ts : Array Token)
    (site : Site) (text : String) :=
  if ts.size == 1 && Vive.Core.ByteLiterals.quoted ts[0]!.text then
    text = ts[0]!.text ∧ ∃ bytes, Grammar.ByteLiterals.Literal text bytes
  else ∃ n, NamedValue books path ts site n ∧ (∃ r, FitsRep r n.number) ∧ text = n.spelling books

theorem initializer_iff : initializer books path ts site = .ok text ↔ Initializer books path ts site text := by
  unfold initializer Initializer
  split
  · by_cases eq : text = ts[0]!.text
    · subst text
      rw [←Grammar.ByteLiterals.measured]
      cases Vive.Core.ByteLiterals.measure ts[0]!.text <;> simp [failAt,Except.isOk,Except.toBool]
    · cases Vive.Core.ByteLiterals.measure ts[0]!.text <;> simp [failAt,eq,Ne.symm eq]
  · constructor
    · intro hit
      obtain ⟨n,read,hit⟩ := bind_ok hit
      cases hit
      have value := named_iff.mp read
      exact ⟨n,value,⟨_,value.fits⟩,rfl⟩
    · rintro ⟨n,read,_,rfl⟩
      simp [named_iff.mpr read,bind,Except.bind,pure,Except.pure]

end ViveProofs.Parser.Layout.Static
