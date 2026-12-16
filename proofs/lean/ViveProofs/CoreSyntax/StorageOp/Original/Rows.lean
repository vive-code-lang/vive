-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Straight

/-! Source-level lexical conditions for a straight physical body.
    Blank rows are omitted by the declaration reader. Labels
    attached to instructions keep their source spelling. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Source (statement)
open Vive.Source.Rows (Row)
open File (written)
open Ebnf (Reference Written)

def Rows (rows : List Row) := ∀ r ∈ rows, written r ≠ [] → Straight (statement (written r)).2

private theorem authored (site : File.Interval file hd rows d) (h : Rows rows) :
    ∀ ln ∈ d.body, Input ln.content := by
  intro ln mem
  have src := Array.mem_toList.mpr mem
  rw [site.instructions,File.retained,List.mem_filterMap] at src
  obtain ⟨r,pick,e⟩ := src
  split at e
  · contradiction
  rename_i nonempty
  cases Option.some.inj e
  exact ⟨rfl,h r pick nonempty⟩

theorem profile (site : File.Interval file hd rows d) (w : Linked.AuthoredWorker ms v m d p)
    (raw : Rows rows) (values : p.valueInputs = []) : Profile p := by
  obtain ⟨body,fields⟩ := linked w (authored site raw)
  exact Output.profile values body fields

private theorem label (w : Linked.AuthoredWorker ms v m d p) (mem : row ∈ d.body)
    (src : row.content = .text row.words) (plain : Literal (statement row.words).2)
    (e : (statement row.words).1 = some name) : Header.Name name := by
  have pos := retained w.mapped mem src plain
  let path := w.input.path
  obtain ⟨i,h⟩ := Array.mem_iff_getElem?.mp pos
  have inside : Linked.locatedRow path w.declaration i row ∈ Linked.locatedBody path w.declaration :=
    Array.mem_iff_getElem?.mpr ⟨i,by simp [h]⟩
  obtain ⟨pre,post,split⟩ := List.append_of_mem (Array.mem_toList.mpr inside)
  obtain ⟨_,hd,sig,run⟩ := w.typed
  have begin_ : (Linked.entry v w.input w.declaration w.source hd).labels = [] := by
    have empty := congrArg Vive.Core.Proc.labels sig.result
    exact empty
  obtain ⟨_,_,valid,_⟩ := Body.read_at begin_ run split e
  exact valid

theorem writtenRow (r : Reference md) (w : Linked.AuthoredWorker ms v m d p)
    (site : File.Interval file hd rows d) (all : Rows rows) (commands : Commands r.rules rows)
    (ln : Row) (mem : ln ∈ rows) : Written r.rules (.ref "storage-line") (Ebnf.StorageProc.printed (written ln)) := by
  open Ebnf.StorageProc in
  refine Written.ref (r.procedures "storage-line" row (by simp [shapes])) (Written.left ?_)
  by_cases empty : written ln = []
  · rw [empty]
    exact Ebnf.Ordinary.labeled (by simp [statement]) (.inl rfl)
  have plain := (all ln mem empty).plain
  have included : File.lineAt file ln ∈ d.body := included site mem empty
  have valid : ∀ k, (statement (written ln)).1 = some k → Header.Name k :=
    fun _ sel => Original.label w included rfl plain.1 sel
  exact Ebnf.Ordinary.labeled valid (.inr (Written.ofTokens (commands ln mem plain)))

end ViveProofs.CoreSyntax.StorageOp.Original
