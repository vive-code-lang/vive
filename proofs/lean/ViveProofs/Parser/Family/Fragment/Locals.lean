-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Family.Fragment.Resolve
import ViveProofs.Text.Join
import ViveProofs.Text.Prefix
import ViveProofs.Wire.Decimal

/-! The physical root position and the nested source line numbers identify
    an invocation. Its local names follow their declaration order. -/
namespace ViveProofs.Parser.Family.Fragment
open Vive.Surface.Frame
open DeclarationFamily (Use)
open FamilyFragment (Active)

def localValue (first : Nat) (active : Active) (i : Nat) :=
  privateStem ++ String.intercalate "_" ((first :: active.root :: active.parents.map Prod.snd).map toString) ++ "_" ++ toString i

def LocalBinding (u : Use) (first : Nat) (active : Active) (key value : String) :=
  ∃ labels name i, u.family.locals? = some labels ∧ (name,i) ∈ labels.toList.zipIdx ∧
    key = "{" ++ name ++ "}" ∧ value = localValue first active i

/-- An added binding comes from a declared local and marks exactly its full spelling. -/
theorem scoped_binding {u : Use} (bound : (u.scoped first active).bindings[key]? = some v) :
    u.bindings[key]? = some v ∨ LocalBinding u first active key v ∧ (key,[(0,v.length)]) ∈ (u.scoped first active).keys := by
  let issued := fun (pair : Substitution.Bindings × LocalKeys) =>
    pair.1[key]? = some v → u.bindings[key]? = some v ∨ LocalBinding u first active key v ∧ (key,[(0,v.length)]) ∈ pair.2
  have original : issued (u.bindings,u.keys) := .inl
  revert bound
  unfold Use.scoped
  split
  · exact original
  · rename_i labels matches_
    refine List.foldlRecOn (motive := issued) _ _ original ?_
    rintro ⟨env,keys⟩ earlier ⟨label,i⟩ hit eq
    dsimp only at eq
    rw [Std.HashMap.getElem?_insert] at eq
    split at eq
    · rename_i same
      cases beq_iff_eq.mp same
      cases Option.some.inj eq
      exact .inr ⟨⟨labels,label,i,matches_,hit,rfl,rfl⟩,.head _⟩
    · rcases earlier eq with kept | ⟨binding,mark⟩
      · exact .inl kept
      · exact .inr ⟨binding,.tail _ mark⟩

private theorem delimiter (n : Nat) : '_' ∉ (toString n).toList := by
  intro h
  have := (Wire.Numeral.rendered n).digits _ h
  contradiction

private theorem decoded (xs : List Nat) (live : xs ≠ []) (i : Nat) :
    ((String.intercalate "_" (xs.map toString) ++ "_" ++ toString i).splitOn "_").filterMap String.toNat? =
      xs.concat i := by
  have parts : Text.Delimited '_' (String.intercalate "_" (xs.map toString)).toList (xs.map toString) := by
    refine Text.Delimited.separate (by simpa using live) ?_
    intro _ hit
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hit
    exact delimiter n
  have scan := parts.snoc (delimiter i)
  have cut : (String.intercalate "_" (xs.map toString) ++ "_" ++ toString i).splitOn "_" =
      (xs.concat i).map toString := by
    apply (Text.splitOn_iff _ '_').mpr
    simpa [List.concat_eq_append, String.toList, String.singleton] using scan
  have read_ (n : Nat) := (Wire.Numeral.rendered n).parse
  rw [cut]
  simp [List.filterMap_map,Function.comp_def,read_]

theorem localValue_address (eq : localValue first active i = localValue second other j) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧ i = j := by
  let tail_ (ns : List Nat) (i : Nat) := String.intercalate "_" (ns.map toString) ++ "_" ++ toString i
  have same : tail_ (first :: active.root :: active.parents.map Prod.snd) i = tail_ (second :: other.root :: other.parents.map Prod.snd) j := by
    unfold localValue at eq
    simp only [String.append_assoc] at eq
    apply String.ext
    unfold tail_
    simp only [String.append_assoc]
    exact List.append_cancel_left (congrArg String.toList eq)
  have parts := congrArg (fun s : String => (s.splitOn "_").filterMap String.toNat?) same
  dsimp only [tail_] at parts
  rw [decoded _ (by simp),decoded _ (by simp)] at parts
  obtain ⟨src,ord⟩ := List.concat_inj.mp parts
  obtain ⟨current,rest⟩ := List.cons.inj src
  exact ⟨current,(List.cons.inj rest).1,(List.cons.inj rest).2,ord⟩

private theorem dropStem (text : String) : (privateStem ++ text).drop privateStem.length = text := by
  apply String.ext
  rw [Text.drop_eq]
  change List.drop privateStem.data.length (privateStem.data ++ text.data) = _
  simp

/-- Resolving a marked spelling to its private symbol preserves the address. -/
theorem privateSymbol_address (eq : privateSymbol (localValue first active i) = privateSymbol (localValue second other j)) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧ i = j := by
  apply localValue_address
  simp only [privateSymbol,localValue,String.append_assoc,dropStem] at eq
  simp only [localValue,String.append_assoc]
  apply congrArg (privateStem ++ ·)
  apply String.ext
  exact List.append_cancel_left (congrArg String.toList eq)

/-- A marked token comes from the stated key in the authored row at
    exactly one of its registered offsets and widths. The first edits
    translate its position back across any later indentation changes. -/
theorem marked_origin {source : LocalRow} (hit : source.marked edits i width) :
    ∃ before e after_, edits = before ++ e :: after_ ∧
      let x := before.foldl (fun n edit => edit.original n) i
      let j := after_.foldl (fun n edit => edit.original n) e.start
      let key := (source.source.drop j).take e.removed
      e.start ≤ x ∧ x < e.start + e.inserted ∧
      ∃ name positions, (name,positions) ∈ source.keys ∧
        (key = name ∨ key = "{" ++ name ++ "}") ∧ (x-e.start,width) ∈ positions := by
  induction edits generalizing i with
  | nil => cases hit
  | cons e rest ih =>
    rw [LocalRow.marked] at hit
    by_cases inside : e.start ≤ i ∧ i < e.start+e.inserted
    · simp only [if_neg (Nat.not_lt.mpr inside.1), if_pos inside.2,List.any_eq_true] at hit
      obtain ⟨⟨name,ps⟩,mem,match_⟩ := hit
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at match_
      exact ⟨[],e,rest,rfl,inside.1,inside.2,name,ps,mem,match_⟩
    · have again : source.marked rest (e.original i) width := by
        by_cases left : i < e.start
        · simpa [left,Replacement.original] using hit
        · have right : ¬ i < e.start+e.inserted := by omega
          simpa [left,right] using hit
      obtain ⟨xs,k,ys,rfl,valid⟩ := ih again
      exact ⟨e::xs,k,ys,rfl,valid⟩

theorem private_token {tokens : Array Vive.Surface.Token} {i : Nat} (at_ : tokens[i]? = some input)
    (out : (Logical.privateTokens sites tokens)[i]? = some result) (changed : result ≠ input) :
    result = {input with text := privateSymbol input.text} ∧
    ∃ origin scope, sites[input.line-1]? = some origin ∧ origin.fragment = some scope ∧
      scope.marked origin.changes (input.column-1) input.text.length := by
  unfold Logical.privateTokens at out
  split at out
  · rw [at_] at out
    exact (changed (Option.some.inj out).symm).elim
  rw [Array.getElem?_map, at_] at out
  have out := Option.some.inj out
  dsimp only at out
  split at out
  · rename_i h
    obtain ⟨_,seen⟩ := Bool.and_eq_true_iff.mp h
    cases row : sites[input.line-1]? with
    | none => simp [row] at seen
    | some site =>
      cases f : site.fragment with
      | none => simp [row,RowOrigin.marked,f] at seen
      | some owner => exact ⟨out.symm,site,owner,rfl,f,by simpa [row,RowOrigin.marked,f] using seen⟩
  · exact (changed out.symm).elim

end ViveProofs.Parser.Family.Fragment
