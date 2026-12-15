-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words
import ViveProofs.CoreSyntax.Physical.Nominal.Order

/-! Restore the authored child selections when deriving product fields. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
open Physical.Nominal (SlotForm)
open Vive.Source (RecordMembers memberName)

private theorem separate {a b head tail : List Char}
    (eq : a ++ ':' :: b = head ++ ':' :: tail) (h : ':' ∉ head) (t : ':' ∉ tail) :
    a = head ∧ b = tail := by
  rcases List.append_eq_append_iff.mp eq with ⟨mid,rfl,e⟩ | ⟨mid,rfl,e⟩ <;>
    cases mid <;> simp_all

private theorem selection (r : Rules g) (nonempty : keys ≠ []) (valid : keys = ["*"] ∨ ∀ x ∈ keys, Header.Name (memberName x))
    (start : ty.startsWith ":") (slot : SlotForm scope raw (memberName child ++ ty) s) :
    Written g lastField (child :: "(" :: keys ++ [")",ty]) := by
  obtain ⟨⟨head,spec,n,v,spelling,os,t,parts,id_,ann,form_,rfl⟩,bare,live⟩ := slot
  change os = none at bare
  subst os
  change (!v) = true at live
  have v0 : v = false := by simpa using live
  subst v
  obtain ⟨cs,begin_⟩ := (Text.startsWith_iff ..).mp start
  change ty.toList = ':' :: cs at begin_
  obtain ⟨split_,clean,clean'⟩ := Text.Delimited.two.mp parts
  change (memberName child).toList ++ ty.toList = _ at split_
  rw [begin_] at split_
  obtain ⟨head_,rfl⟩ := separate split_ clean clean'
  have first : Header.Name (memberName child) := by
    have eq : memberName child = n := String.ext (by simpa [Header.vacancy] using head_.trans id_.2)
    exact eq.symm ▸ id_.1
  have suffix : ty = ":" ++ spec := String.ext begin_
  cases ann with
  | plain same =>
    have word : spelling = spec := same.join
    obtain ⟨_,body,_⟩ := form_
    have last : Written g (.seq (.literal ":") storageType) [ty] := by
      apply Written.small
      rw [suffix,←word,Text.compact_append]
      exact (Packed.lit ":").seq (source_type r.types r.nums body)
    have chosen : Written g choices keys := by
      rcases valid with rfl | valid
      · exact (Written.lit "*").left
      cases keys with
      | nil => contradiction
      | cons k ks =>
        have names := Written.many (g:=g) (ws:=ks) (fun x mem => memberWord (valid x (.tail _ mem)))
        exact ((memberWord (valid k (.head _))).seq names).right
    have finish := chosen.seq ((Written.lit ")").seq last)
    have all := (memberWord first).seq ((Written.lit "(").seq finish)
    exact (all.grant (r.forms "selected-field" selected (by simp [shapes]))).right

/-- A bare name or marker remains one word. A slot may instead expand
    to the exact group of words around its selected member names. -/
inductive Spelling (g : Grammar.Rules) : List String → List String → Prop where
  | nil : Spelling g [] []
  | cons (plain : ':' ∉ x.toList → group = [x])
      (slot : ∀ {scope d s}, SlotForm scope d x s → Written g lastField group)
      (rest : Spelling g xs ws) : Spelling g (x :: xs) (group ++ ws)

private theorem plain (r : Rules g) (h : Spelling g xs ws) (x) : Spelling g (x :: xs) (x :: ws) :=
  .cons (group:=[x]) (fun _ => rfl) (fun s => (r.slot s.1).left) h

private theorem identity (r : Rules g) (ws) : Spelling g ws ws := by
  induction ws with
  | nil => exact .nil
  | cons x _ ih => exact plain r ih x

private def opened : Option (String × List String) → List String
  | none => []
  | some (child,ks) => child :: "(" :: ks.reverse

private def names (ws : List String) : Option (String × List String) → Prop
  | none => True
  | some (_,ks) => ks = ["*"] ∧ ws.head? = some ")" ∨ ∀ x ∈ ks, Header.Name (memberName x)

private theorem collect (r : Rules g) (valid : names ws state)
    (out : RecordMembers.collectSelections ws state = some result) :
    Spelling g result.1 (opened state ++ ws) := by
  rw [Physical.Nominal.selection_order] at out
  induction ws, state using Physical.Nominal.fieldChoices.induct generalizing result with
  | case1 => cases out; exact .nil
  | case2 child rest ih =>
    rw [Physical.Nominal.fieldChoices] at out
    exact ih (by simp [names]) out
  | case3 ty rest child keys ih =>
    rw [Physical.Nominal.fieldChoices] at out
    obtain ⟨_,guarded,tail⟩ := Option.bind_eq_some.mp out
    obtain ⟨⟨xs,paths⟩,read,done⟩ := Option.bind_eq_some.mp tail
    cases done
    simp [guard] at guarded
    have chosen : keys.reverse = ["*"] ∨ ∀ x ∈ keys.reverse, Header.Name (memberName x) := by
      rcases valid with ⟨rfl,_⟩ | ok
      · exact .inl rfl
      · exact .inr (by simpa using ok)
    have group {scope raw s} (item : SlotForm scope raw (memberName child ++ ty) s) := selection r (keys:=keys.reverse) (by simpa using guarded.1) chosen guarded.2 item
    have colon : ':' ∈ (memberName child ++ ty).toList := by
      obtain ⟨cs,h⟩ := (Text.startsWith_iff ..).mp guarded.2
      change ':' ∈ (memberName child).toList ++ ty.toList
      rw [h,List.mem_append]
      exact .inr (.head _)
    have seq := Spelling.cons (fun h => (h colon).elim) (fun h => group h) (ih (by trivial) read)
    simpa [opened,List.append_assoc] using seq
  | case4 key rest child keys _ ih =>
    rw [Physical.Nominal.fieldChoices] at out <;> try assumption
    obtain ⟨_,guarded,tail⟩ := Option.bind_eq_some.mp out
    simp [guard] at guarded
    have valid' : names rest (some (child,key::keys)) := by
      cases good : Vive.Identifier.valid (memberName key) true
      · obtain ⟨rfl,rfl,stop⟩ := guarded good
        exact .inl ⟨rfl,stop⟩
      · rcases valid with ⟨_,stop⟩ | known
        · have eq : key = ")" := Option.some.inj stop
          subst key
          exact (by decide : ¬ Vive.Identifier.valid (memberName ")") true) good |>.elim
        · exact .inr (List.forall_mem_cons.mpr ⟨(Grammar.Lexical.name_iff _ true).mp good,known⟩)
    simpa [opened,List.append_assoc] using ih valid' tail
  | case5 word rest _ ih =>
    rw [Physical.Nominal.fieldChoices] at out <;> try assumption
    obtain ⟨⟨xs,paths⟩,read,done⟩ := Option.bind_eq_some.mp out
    cases done
    exact plain r (ih valid read) word
  | case6 => contradiction

theorem selections (r : Rules g) (ws) : Spelling g (RecordMembers.selections ws).1 ws := by
  unfold RecordMembers.selections
  split
  · cases e : RecordMembers.collectSelections ws none with
    | none => exact identity r ws
    | some result => exact collect r (by trivial) e
  · exact identity r ws

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
