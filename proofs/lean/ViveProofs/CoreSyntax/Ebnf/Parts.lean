-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameSequence

/-! A sequence of physical words corresponds to a sequence of
    terminal blocks. Packing is local to each word, so punctuation
    remains attached without losing boundaries between arguments. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Grammar.Rule (token ref many)

theorem Packed.identifier : Packed g (token "NAME") s ↔ Header.Name s := by
  constructor
  · rintro ⟨ts,ok,rfl⟩
    obtain ⟨w,rfl,valid⟩ := name_iff.mp ok
    simpa using valid
  · exact Packed.name

def Parts (g : Rules) (term : Rule) (words ts : List String) :=
  ∃ chunks : List (List String), words = chunks.map pack ∧ ts = chunks.flatten ∧ ∀ c ∈ chunks, Accepts g term c

theorem parts_iff : (∃ts, Parts g term ws ts) ↔ ∀w ∈ ws, Packed g term w := by
  constructor
  · rintro ⟨_,chunks,rfl,_,form⟩ word mem
    obtain ⟨c,where_,rfl⟩ := List.mem_map.mp mem
    exact ⟨c,form c where_,rfl⟩
  · intro all
    induction ws with
    | nil => exact ⟨[],[],rfl,rfl,by simp⟩
    | cons x xs ih =>
      obtain ⟨⟨part,ok,printed⟩,tail⟩ := List.forall_mem_cons.mp all
      obtain ⟨_,chunks,rfl,_,proof⟩ := ih tail
      exact ⟨_,part::chunks,by simp [printed],rfl,List.forall_mem_cons.mpr ⟨ok,proof⟩⟩

theorem repeated : Accepts g (many term) ts ↔ ∃ws, Parts g term ws ts := by
  have link {ts} : Accepts g (many term) ts ↔
      ∃ chunks, (∀ ws ∈ chunks, Accepts g term ws) ∧ ts = List.flatMap id chunks :=
    series (fun _ => ⟨fun t => ⟨_,t,rfl⟩,fun ⟨_,ok,h⟩ => h.symm ▸ ok⟩)
  rw [link]
  simp only [List.flatMap,List.map_id_fun]
  constructor
  · rintro ⟨chunks,shape,rfl⟩; exact ⟨_,chunks,rfl,rfl,shape⟩
  · rintro ⟨_,parts,_,rfl,h⟩; exact ⟨parts,h,rfl⟩

theorem nonempty_series : Accepts g (.seq term (many term)) ts ↔ ∃ws, ws ≠ [] ∧ Parts g term ws ts := by
  rw [sequence]
  constructor
  · rintro ⟨head,tail,rfl,token_,rest⟩
    obtain ⟨_,chunks,_,rfl,each⟩ := repeated.mp rest
    exact ⟨(head::chunks).map pack,List.cons_ne_nil _ _,head::chunks,rfl,rfl,List.forall_mem_cons.mpr ⟨token_,each⟩⟩
  · rintro ⟨words,full,chunks,rfl,rfl,each⟩
    cases chunks with
    | nil => simp at full
    | cons first rest =>
      obtain ⟨h,t⟩ := List.forall_mem_cons.mp each
      exact ⟨first,rest.flatten,rfl,h,repeated.mpr ⟨_,rest,rfl,rfl,t⟩⟩

end ViveProofs.CoreSyntax.Ebnf

