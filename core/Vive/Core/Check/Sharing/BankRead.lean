-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.BankRows
import Vive.Core.Result.Lists
import Vive.Core.Typing.Contracts
import Std.Data.DHashMap.Internal.RawLemmas

/-! Look up an inferred bank row in the producer's actual lazy table and
    recover the corresponding source-site and provider guarantees. -/
namespace Vive.Core.BankEffects
open Std.DHashMap.Internal

private theorem map_lookup {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (f : α → β → γ) {k : α} {v : β} (h : m[k]? = some v) : (m.map f)[k]? = some (f k v) := by
  rw [←Std.HashMap.mem_toList_iff_getElem?_eq_some] at h ⊢
  simp only [Std.HashMap.toList,Std.DHashMap.Const.toList,Raw.Const.toList_eq_toListModel_map,List.mem_map] at h ⊢
  let raw : Raw₀ α (fun _ => β) := ⟨m.inner.val,m.inner.property.size_buckets_pos⟩
  have perm := Raw₀.toListModel_map (m := raw) (f := f)
  obtain ⟨⟨k',v'⟩,mem,rfl,rfl⟩ := h
  refine ⟨_,perm.mem_iff.mpr (List.mem_map.mpr ⟨⟨_,_⟩,mem,rfl⟩),rfl⟩

private theorem lookup {p : Checked} (hit : p.findProc? name = some q) :
    (index p.proceduresByName)[name]? = some (q, Thunk.mk fun _ => uses q) := by
  apply map_lookup
  exact (Typing.Contracts.indexed _ _).trans hit

theorem forwarding_selected {p : Checked} (chosen : p.methods.select inst = .ok inst) (found : p.findProc? inst.name = some q)
    (bound : i < q.decl.args.length)
    (read : forwarding p.methods (index p.proceduresByName) (inst,i) = .ok children) :
    i ∉ inherited q ∧ ∃ sites, q.reachable = .ok sites ∧ ∀ s ∈ sites, Safe q.decl.args.length i s children := by
  unfold forwarding at read
  obtain ⟨target,sel,read⟩ := Result.bind_ok read
  cases Except.ok.inj (chosen.symm.trans sel)
  simp only [lookup found] at read
  obtain ⟨rows,table,read⟩ := Result.bind_ok read
  obtain ⟨items,seen,read⟩ := Result.bind_ok read
  obtain ⟨origin,sites,known,check⟩ := read_row table bound (Result.of_mapError seen)
  have names : children.map key = items.map key := by
    rw [←Except.ok.inj read,List.map_map]
    apply List.map_congr_left
    rintro ⟨q,j⟩ _
    rfl
  exact ⟨origin,sites,known,fun s h => by simpa only [Safe,names] using check s h⟩

theorem forwarding_safe {p : Checked} (plain : p.methods = []) (found : p.findProc? inst.name = some q)
    (bound : i < q.decl.args.length)
    (read : forwarding p.methods (index p.proceduresByName) (inst,i) = .ok children) :
    i ∉ inherited q ∧ ∃ sites, q.reachable = .ok sites ∧ ∀ s ∈ sites, Safe q.decl.args.length i s children :=
  forwarding_selected (by rw [plain]; rfl) found bound read

theorem bank_provider (no : i ∉ inherited q) (byte : s.ty.isByteView) : Typing.ProviderKeeps q.decl i s := by
  unfold Typing.ProviderKeeps
  split
  · rename_i w yes
    simpa [byte,inherited,yes] using no
  all_goals exact .inl byte

theorem bank_keeps {ty : Ty} (byte : ty.isByteView) (bound : i < arity) (no : i ∉ writes arity ins) :
    Typing.Keeps d i ty ins := by
  cases ins <;> try trivial
  rename_i op y z
  simp only [Typing.Keeps,byte,if_true]
  cases op <;> try trivial
  case move a b =>
    change i ≠ a ∧ i ≠ b
    simpa [writes] using no
  case bank k =>
    cases k <;> try trivial
    case save j _ | restore _ j =>
      change i ≠ j
      simpa [writes] using no
    case cleanup => simp [writes,bound] at no

end Vive.Core.BankEffects
