-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lookup.Expand
import ViveProofs.Codes.Lookup.Producer.Capacity
import ViveProofs.Codes.Lookup

/-! The production key reader supplies distinct, nonempty labels
    carrying representable tags. Given the sizes of the produced
    tables, binary search is exact on every possible input. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Grammar.Lexical (Name)
namespace Lookup
open Codes.Lookup (keysFor Valid bytes bytes_inj query Origin)
open Codes.Lookup.Producer (generated Capacity Admissible)

theorem header_live (o : Origin files q) : o.index < (o.text.splitOn "\n").length := by
  by_cases bad : o.index < (o.text.splitOn "\n").length
  · exact bad
  have tail : (o.text.splitOn "\n").drop (o.index+1) = [] := List.drop_eq_nil_of_le (by omega)
  have closed := o.closed
  rw [tail] at closed
  contradiction

theorem original_present (o : Origin files q) : Present o.doc := by
  unfold Origin.doc
  rw [←document_eq (header_live o)]
  exact present_block

private theorem distinct {xs : List Codes.Entry} (h : (xs.map Prod.fst).Nodup) :
    ((xs.map utf8).map Prod.fst).Nodup := by
  rw [List.map_map]
  simp only [List.Nodup,List.pairwise_map] at h ⊢
  exact h.imp (fun ne same => ne (bytes_inj (congrArg Array.toList same)))

private theorem name_filled (ok : Grammar.Lexical.Name name) : name.toUTF8.data ≠ #[] := by
  intro empty
  have same : bytes name = bytes "" := congrArg Array.toList empty
  have e := bytes_inj same
  subst name
  exact ok

private theorem legal (m : Members d es) : Codes.Legal es := m.2.choose_spec.legal Codes.Indexed.empty.legal

private theorem Mapped.bounds (h : Mapped j es rs ks) (fits : ∀ e ∈ es, e.2 < 2^64) :
    ∀ k ∈ ks, k.1 ≠ #[] ∧ k.2 < 2^64 := by
  induction h with
  | empty => simp
  | next first _ ih =>
    rw [List.forall_mem_cons] at fits ⊢
    exact ⟨⟨first.1,fits.1⟩,ih fits.2⟩

theorem Labels.admissible (l : Labels d f es ks) (m : Members d es) : Admissible ks.toArray := by
  have ok := legal m
  cases f with
  | none =>
    rw [l]
    refine ⟨distinct ok.keys,?_⟩
    intro key mem
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨name_filled (ok.bounds _ hit).1,(ok.bounds _ hit).2⟩
  | some _ =>
    obtain ⟨_,_,_,mapped,unique⟩ := l
    exact ⟨unique,mapped.bounds (fun _ mem => (ok.bounds _ mem).2)⟩

theorem Plan.nonempty (h : Plan d f ks) : 0 < ks.length := by
  obtain ⟨_,m,l⟩ := h
  rw [l.size]
  exact List.length_pos_iff.mpr m.1

theorem Plan.admissible (h : Plan d f ks) : Admissible ks.toArray := by
  obtain ⟨_,m,l⟩ := h
  exact l.admissible m

theorem Plan.serves (h : Plan d f ks) (c : Capacity ks.toArray) : Serves (generated ks.toArray) ks :=
  ⟨Codes.Lookup.Producer.count_tags _,fun _ mem => h.admissible.hit c mem⟩

theorem Plan.query_iff (h : Plan d f ks) (c : Capacity ks.toArray) :
    query (generated ks.toArray) input = some tag ↔ (input.toArray,tag.toNat) ∈ ks :=
  h.admissible.hit_iff c

theorem keys_query_iff (present : Present doc) (loaded : keys doc field = .ok xs) (c : Capacity xs) :
    query (generated xs) input = some tag ↔ (input.toArray,tag.toNat) ∈ xs.toList := by
  have h := (keys_iff present).mp loaded
  simpa using h.query_iff (input:=input) (tag:=tag) (by simpa using c)

theorem keys_valid (read : Vive.Surface.Frame.CodeGroup.read d.header (Vive.Surface.Frame.CodeColumns.vocabulary d).body = .ok g)
    (filled : Present d) (accepted : Vive.Surface.Frame.CodeColumns.header g d locate = .ok out)
    (loaded : keys d field = .ok xs) (c : Capacity xs) : Valid (generated xs) g (keysFor d field) := by
  have l := (labels_iff read filled).mp loaded
  have m := (Codes.read_sound read).numbered
  have a := l.aligned m filled (numbering_of_header l accepted)
  apply a.valid_iff.mpr
  have h : Plan d field xs.toList := ⟨_,m,l⟩
  simpa using h.serves (by simpa using c)

theorem Plan.returns_iff (h : Plan d f ks) (c : Capacity ks.toArray)
    (worker : Codes.Lookup.Kernel graph proc) (image : worker.image = generated ks.toArray) (args : Codes.Lookup.Input) :
    Codes.Lookup.Returns graph proc args (some tag) ↔ (args.data.toArray,tag.toNat) ∈ ks := by
  rw [worker.returns_iff,image,h.query_iff c]

end Lookup

end ViveProofs.Parser.Family
