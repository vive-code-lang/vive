-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Bodies

/-! Packed workers reproduce byte-for-byte at shared symbols when
    monomorphic source bodies are reselected for a different root list. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)

variable (old : Basis p roots trust archive w g providerSet) (op : w.named = [])
    (new : Basis p more allowed saved v h providerSet₂) (np : v.named = [])
    (same : Resolution.Concrete p)
include old op new np

omit new np in
theorem lookup (m : q ∈ g.procs) : w.byName[w.root q.decl.name]? = some (Rebase.body w.index g q) := by
  rw [old.lookup,Typing.Contracts.indexed]
  exact Instances.procedure_iff.mp (installed old op m)

include same in
private theorem present (x : q ∈ g.procs) (y : q ∈ h.procs) :
    w.root q.decl.name = v.root q.decl.name ∧
      Body.pack (Rebase.body w.index g q) = Body.pack (Rebase.body v.index h q) := by
  have check := packed old op new np same x y
  rw [indexed old op x,indexed new np y] at check
  exact ⟨(assignment old op x).1.trans (assignment new np y).1.symm,check⟩

include same in
theorem shared_body {k : String} (left : w.byName[k]? = some a) (right : v.byName[k]? = some b) : Body.pack a = Body.pack b := by
  rw [old.lookup,Typing.Contracts.indexed] at left
  rw [new.lookup,Typing.Contracts.indexed] at right
  obtain ⟨q,x,_,src,rfl⟩ := origin old op left
  obtain ⟨r,y,_,dst,rfl⟩ := origin new np right
  rw [(assignment old op x).1] at src
  rw [(assignment new np y).1] at dst
  have key := (Symbol.exact_iff.mp (src.trans dst.symm)).2.1
  change q.decl.name = r.decl.name at key
  have lookup := ((original (selected old op)).mp x).2
  rw [key] at lookup
  cases Except.ok.inj (lookup.symm.trans ((original (selected new np)).mp y).2)
  exact (present old op new np same x y).2

omit old op new np in
def Projection (w v : Workers) :=
  ∀ (k : String) b, v.byName[k]? = some b → ∃ a, w.byName[k]? = some a ∧ Body.pack a = Body.pack b

include same in
theorem projects (subset : v.reads ⊆ w.reads) : Projection w v := by
  intro k r found
  rw [new.lookup,Typing.Contracts.indexed] at found
  obtain ⟨q,y,live,rfl,rfl⟩ := origin new np found
  have need := (reads_iff old op).mp (subset live)
  have read := ((original (selected new np)).mp y).2
  have x := (original (selected old op)).mpr ⟨need,read⟩
  obtain ⟨sym,body⟩ := present old op new np same x y
  rw [←sym]
  exact ⟨_,lookup old op x,body⟩

omit old op new np in
theorem select_projection (ran : Workers.prepare p roots trust archive = .ok w)
    (plain : w.named = []) (mono : Resolution.Concrete p) (smaller : ns ⊆ w.reads) :
    (∃ v, Workers.prepare p ns grants saved = .ok v ∧ Projection w v) ↔ ∀ k, Requires p ns k → k ∈ grants := by
  rw [←prepare_iff ran plain smaller]
  constructor
  · exact fun h => h.imp fun _ both => both.1
  · rintro ⟨v,ready⟩
    obtain ⟨empty,sub⟩ := retained ran plain smaller ready
    obtain ⟨_,_,a⟩ := NativeWorkers.basis ran
    obtain ⟨_,_,b⟩ := NativeWorkers.basis ready
    exact ⟨v,ready,projects a plain b empty mono sub⟩

omit old op new np in
/-- A successful unnumbered request for a source-built library gives
    a reusable image of the entire source closure. Any list of anchors
    from the actual read set can be prepared with the required grants.
    Its packed workers are the corresponding original native workers. -/
theorem reanchor {req : LinkRequest} (history : Resolution.Grounded inputs units)
    (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    ∃ p w, link units = .ok p ∧
      Workers.prepare p (rootsFor req.selection req.exports) req.trusted (.ofList req.archiveWorkers) = .ok w ∧
      ∀ ns, ns ⊆ out.reads → ∀ grants saved,
        (∃ v, Workers.prepare p ns grants saved = .ok v ∧ Projection w v) ↔ ∀ k, Requires p ns k → k ∈ grants := by
  obtain ⟨p,l,_,_,linked,cert⟩ := Plans.compiled ran
  have empty : l.workers.named = [] := by simpa [cert.units.specialized] using plain
  rw [cert.units.sources]
  exact ⟨p,l.workers,linked,cert.layout.prepared,fun _ sub _ _ =>
    select_projection cert.layout.prepared empty (history.concrete linked) sub⟩

end ViveProofs.Packages.Reselection
