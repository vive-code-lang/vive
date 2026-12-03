-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Registry

/-! Logical closure populates member tables. Existing names, lexical
    imports, saved type bindings and type definitions determine the
    same lookup before and after closing those tables. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open Std (HashMap)

def Unchanged (m next : Interface) := next = {m with members := next.members}

theorem Unchanged.origin (h : Unchanged m n) : n.origin = m.origin := by unfold Unchanged at h; rw [h]; rfl

theorem Unchanged.types (h : Unchanged m n) : n.types = m.types := by unfold Unchanged at h; rw [h]

theorem Unchanged.bindings (h : Unchanged m n) : n.typeBindings = m.typeBindings := by unfold Unchanged at h; rw [h]

theorem Unchanged.imports (h : Unchanged m n) : n.imports = m.imports := by unfold Unchanged at h; rw [h]

theorem Unchanged.builtin (h : Unchanged m n) : n.builtin name = m.builtin name := by simp [Interface.builtin,h.types]

inductive Replaced : Option Interface → Option Interface → Prop where
  | missing : Replaced none none
  | module_ (h : Unchanged m next) : Replaced (some m) (some next)

theorem Replaced.refl (x) : Replaced x x := by cases x <;> first | exact .missing | exact .module_ rfl

structure Snapshot (s t : Scope) : Prop where
  before : Coherent s
  after : Coherent t
  names : t.names = s.names
  modules : ∀ k : String, Replaced s.modules[k]? t.modules[k]?

theorem snapshot (ok : Batch s ms t out) (coh : Coherent s) (known : Loaded s ms) : Snapshot s t := by
  obtain ⟨names,after⟩ := ok.scope coh
  refine ⟨coh,after,names,?_⟩
  intro k
  by_cases local_ : ∃ m ∈ ms, m.origin = k
  · obtain ⟨m,mem,rfl⟩ := local_
    obtain ⟨next,_,got,closed⟩ := ok.stored known mem
    have src := known m mem
    unfold Known at got src
    rw [closed.origin] at got
    rw [src,got]
    exact .module_ closed.header
  rw [ok.external (fun m mem eq => local_ ⟨m,mem,eq⟩)]
  exact .refl _

theorem Snapshot.missing {k : String} (r : Snapshot s t) (miss : s.modules[k]? = none) : t.modules[k]? = none := by
  have move := r.modules k
  rw [miss] at move
  cases got : t.modules[k]? <;> first | rfl | (rw [got] at move; cases move)

theorem Snapshot.retrieves {k : String} (r : Snapshot s t) (read : s.modules[k]? = some m) :
    ∃ next, t.modules[k]? = some next ∧ Unchanged m next := by
  have move := r.modules k
  rw [read] at move
  cases got : t.modules[k]? <;> rw [got] at move <;> cases move
  exact ⟨_,rfl,by assumption⟩

theorem Snapshot.located (r : Snapshot s t) (sel : Locates s q owner) :
    ∃ next, Locates t q next ∧ Unchanged owner next := by
  obtain ⟨v,hit,info⟩ := r.retrieves sel.2
  exact ⟨v,⟨by rw [r.names,info.origin]; exact sel.1,by unfold Known; rw [info.origin]; exact hit⟩,info⟩

theorem Snapshot.binding (r : Snapshot s t) (metadata : Unchanged m next) (read : Binding s m q dest) :
    ∃ u, Binding t next q u ∧ Unchanged dest u := by
  cases read with
  | exact hit =>
    obtain ⟨v,has,same⟩ := r.retrieves hit
    exact ⟨v,.exact has,same⟩
  | saved free bound slot =>
    obtain ⟨v,has,same⟩ := r.retrieves slot
    exact ⟨v,.saved (r.missing free) (by rw [metadata.bindings]; exact bound) has,same⟩
  | lexical free bound loc =>
    obtain ⟨v,has,same⟩ := r.located loc
    exact ⟨v,.lexical (r.missing free) (by rw [metadata.bindings]; exact bound)
      (by rw [metadata.imports]; exact has),same⟩

theorem Snapshot.bound (r : Snapshot s t) (info : Unchanged m next) (src : s.binding? m q = .ok owner) :
    ∃ u, t.binding? next q = .ok u ∧ Unchanged owner u := by
  obtain ⟨u,binding_,metadata⟩ := r.binding info ((binding_iff r.before).mp src)
  exact ⟨u,(binding_iff r.after).mpr binding_,metadata⟩

end ViveProofs.Effects.Package.Types
