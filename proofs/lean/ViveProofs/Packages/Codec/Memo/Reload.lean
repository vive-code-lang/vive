-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Packets

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package.MemoFile (Contents read readFrom decode)

/-- The header and key in the two lookup tables originate from
    the same output row. Later entries with the same name replace both. -/
def Originates (rows : List OutputRow) (c : Contents) :=
  ∀ n line tags p, c.encoded[n]? = some (line,tags) →
    (Std.HashMap.ofList c.previous.toList)[n]? = some p →
    ∃ r ∈ rows, r.entry.1 = n ∧ r.header.text = line ∧ r.entry.2.key.encode = p.key.encode

private theorem pushed {rows : List OutputRow} (prev : Originates rows c) (mem : x ∈ rows)
    (name : head.1 = x.entry.1) : Originates rows (c.push head x.header.text x.entry.2.key.encode) := by
  obtain ⟨n,f,t⟩ := head
  intro k line tags p header_ saved
  change (c.encoded.insert n (x.header.text,t))[k]? = some (line,tags) at header_
  have m : (c.push (n,f,t) x.header.text x.entry.2.key.encode).previous.toList =
      c.previous.toList ++ [(n,⟨f,.stored x.entry.2.key.encode⟩)] := by simp [Contents.push]
  rw [m,snoc] at saved
  by_cases eq : n = k
  · subst k
    simp at saved header_
    cases saved
    exact ⟨x,mem,name.symm,header_.1,rfl⟩
  · simp [Std.HashMap.getElem?_insert,eq] at header_ saved
    exact prev _ _ _ _ header_ saved

private theorem consume (xs : List OutputRow) (ok : ∀ p ∈ xs, Decodes p.header.text p.entry)
    (texts : Array String) (i : Nat) (c : Contents) (rest : texts.toList.drop i = lines xs)
    (orig : Originates rows c) (sub : xs ⊆ rows) :
    ∃ s, readFrom texts i c = .ok s ∧ s.previous.toList = c.previous.toList ++ xs.map (stored ∘ OutputRow.entry) ∧ Originates rows s := by
  induction xs generalizing i c with
  | nil =>
    have empty := congrArg List.length rest
    simp [lines] at empty
    have no : ¬ i < texts.size := by omega
    rw [readFrom,dif_neg no]
    exact ⟨c,rfl,by simp,orig⟩
  | cons x xs ih =>
    change texts.toList.drop i = x.header.text :: x.entry.2.key.encode :: lines xs at rest
    have pick (k : Nat) : texts[i+k]? = (x.header.text :: x.entry.2.key.encode :: lines xs)[k]? := by
      rw [←rest,List.getElem?_drop];simp
    have first : texts[i]? = some x.header.text := by simpa using pick 0
    have second : texts[i+1]? = some x.entry.2.key.encode := by simpa using pick 1
    have tail : texts.toList.drop (i+2) = lines xs := by simpa using congrArg (List.drop 2) rest
    obtain ⟨valid,head⟩ := Array.getElem?_eq_some_iff.mp first
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    unfold Decodes at one
    cases h : decode x.header.text <;> rw [h] at one
    · contradiction
    rename_i v
    obtain ⟨name,frame⟩ := Prod.mk.inj (Except.ok.inj one)
    let acc := c.push v x.header.text x.entry.2.key.encode
    have start := pushed orig (sub List.mem_cons_self) name
    obtain ⟨loaded,got,pack,found⟩ := ih more (i+2) acc tail start (fun _ m => sub (List.mem_cons_of_mem _ m))
    refine ⟨loaded,?_,?_,found⟩
    · rw [readFrom,dif_pos valid,head]
      dsimp only
      rw [h]
      simp only [bind,Except.bind,second]
      exact got
    · rw [pack]
      have push_ : acc.previous.toList = c.previous.toList ++ [stored x.entry] := by
        unfold acc Contents.push
        simp [name,frame,stored,Cost.Cache.onDisk]
      simp [push_]

theorem located (xs : List OutputRow) (ok : ∀ p ∈ xs, Decodes p.header.text p.entry) :
    ∃ c, read (lines xs).toArray = .ok c ∧ c.previous.toList = xs.map (stored ∘ OutputRow.entry) ∧ Originates xs c :=
  consume xs ok (lines xs).toArray 0 {} rfl (by simp [Originates]) (by simp)

/-- Reusing header lines and printing fresh headers preserves every
    frame and key in order, given readback of the new header texts. -/
theorem receipt (align : Aligned r) (old : Coherent c) (from_ : Carries c.previous.toList r)
    (valid : ∀ row ∈ publication r c inc, Recoverable row.header) :
    (certify r.cache (lines (publication r c inc)).toArray).isOk := by
  let xs := publication r c inc
  have entries : xs.map OutputRow.entry = r.cache := (inventory align).1
  obtain ⟨s,done,eq,_⟩ := located xs (decoded align old from_ valid)
  exact (certify_iff ..).mpr ⟨s,done,by simpa [←List.map_map,entries] using eq⟩

end ViveProofs.Packages.Codec.Memo
