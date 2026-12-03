-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Capture

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Machine
open Vive.Compiler.Correspondence

namespace Sites

/-- Transfer a public return effect across instruction alignment. -/
def Transfer (p : Checked) (q : CheckedProc) (target : Checked) (b : CheckedProc) :=
  ∀ pol xs m ok slots after fuel, Returns p pol fuel (frame q xs) m ok slots after →
    ∃ n, Returns target pol n (frame b xs) m ok slots after

private theorem transfer (c : Alignment.Certificate p g root) (member : name ∈ c.names)
    (source : p.findProc? name = some q) (target : g.findProc? name = some b)
    (local_ : q.decl.nativeLeaf = none) : Transfer p q g b := by
  intro pol args m ok slots after fuel run_
  let d : Alignment.Certificate p g name := ⟨c.names,member,c.lookup⟩
  obtain ⟨out,run_,pref⟩ := run_
  obtain ⟨n,answer,done,eq⟩ := d.execute source target local_ run_
  cases answer with
  | fault => contradiction
  | returned ok' vals =>
    cases eq
    exact ⟨n,out,done,pref⟩

private theorem Transfer.fold (f : Transfer p q g b) (h : Transform p q k op) : Transform g b k op := by
  intro pol m x ok state
  obtain ⟨_,exec⟩ := h pol m x ok state
  exact f _ _ _ _ _ _ _ exec

private theorem Transfer.relate (f : Transfer p q g b) (h : Related op p q k) : Related op g b k := by
  intro pol m x y left right
  obtain ⟨_,r,exec,answer⟩ := h pol m x y left right
  obtain ⟨n,done⟩ := f _ _ _ _ _ _ _ exec
  exact ⟨n,r,done,answer⟩

theorem Transfer.meaning (f : Transfer p q g b) (h : Meaning op p q k) : Meaning op g b k := by
  cases op with
  | hashRef | foldRef => exact f.fold h
  | equalRef | compareRef => exact f.relate h
  | hash =>
    intro pol m x ready old
    obtain ⟨_,exec⟩ := h pol m x ready old
    exact f _ _ _ _ _ _ _ exec
  | equal =>
    intro pol m x y a b
    obtain ⟨_,exec⟩ := h pol m x y a b
    exact f _ _ _ _ _ _ _ exec
  | compare =>
    intro pol m x y a b
    obtain ⟨_,tag,exec,rank⟩ := h pol m x y a b
    obtain ⟨n,replay⟩ := f _ _ _ _ _ _ _ exec
    exact ⟨n,tag,replay,rank⟩

/-- The selected-worker meaning also holds on the exact expansion of
    the admitted operation used by the specialization correspondence. -/
theorem logical (t : Surface.Selected linked src catalog root) (coverage : Covered t.selection)
    (hit : (kind,ty) ∈ t.selection.keys.requests) :
    Sound src.records t.selection.meaning t.selection.keys (kind,ty) := by
  intro q found
  let key := t.selection.keys.name kind ty
  obtain ⟨a,b,src_,dst,same⟩ := t.selection.forward.lookup key (t.reconstructed_covered found)
  cases Option.some.inj (src_.symm.trans found)
  obtain ⟨w⟩ := coverage (kind,ty) hit b dst
  have f := transfer t.selection.backward (t.selection_covered dst).2 dst found w.ordinary
  exact ⟨⟨same.header.2.1.trans w.ordinary,w.plan,w.declared,f.meaning w.meaning⟩⟩

end Sites

end ViveProofs.Libraries.StructuralKeys
