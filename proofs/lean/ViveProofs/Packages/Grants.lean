-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Environment
import ViveProofs.Packages.Symbols
import ViveProofs.Packages.Storage

/-! The grants published on an opaque worker follow direct and transitive
    uses of host providers and concrete storage providers. -/
namespace ViveProofs.Packages.Grants
open Vive.Core Vive.Compiler.Package

/-- A provider introduces its own origin, an assembly or region grant,
    or the inherited grants of a previously linked object. -/
def Provider (q : CheckedProc) (name : String) :=
  match q.decl.nativeLeaf with
  | some (.linked w) => name ∈ w.grants
  | some (.assembly _) => name = "asm:" ++ q.decl.origin
  | some (.region ..) => name = "region:" ++ q.decl.origin
  | some (.external _) | some (.indirect _) | some (.ambient _) => name = q.decl.origin
  | none => False

def Direct (p : Checked) (q : CheckedProc) (name : String) :=
  Provider q name ∨ ∃ r a, Storage.Owns p.records (Storage.slots q) r a ∧ a.callee? = none ∧ r.origin = name

def Cleanup (p : Checked) (q : CheckedProc) (n : String) :=
  ∃ r a, Storage.Owns p.records (Storage.slots q) r a ∧ a.callee? = some n

def sources (p : Checked) : Symbols CheckedProc where
  name q := q.decl.name
  calls q n := (q.callSites.isOk ∧ ∃ types, q.Invokes n types) ∨ Cleanup p q n
  offers := Direct p

def Requires (p : Checked) (worker grant : String) := (sources p).Requires p.procs worker grant

theorem describes (h : grantSite (StorageProvider.required? p.records) q = .ok r) : (sources p).Describes q r := by
  obtain ⟨used,hit,done⟩ := Result.bind_ok h
  change Storage.required p.records (Storage.slots q) = .ok used at hit
  cases done
  refine ⟨rfl,?_,?_⟩
  · intro n
    simp only [sources,List.mem_append,Environment.calls_iff,List.mem_filterMap,Prod.exists,Cleanup,
      Storage.required_iff hit]
  intro n
  unfold sources Direct
  dsimp only
  rw [mem_eraseDups,List.mem_append]
  apply or_congr
  · unfold Provider CheckedProc.providerGrants Proc.providerGrants
    cases q.decl.nativeLeaf with
    | none => simp
    | some w => cases w <;> simp
  · simp only [Exports.hostOrigins_iff,Storage.required_iff hit]

/-- Exact host grant inventory, accounting for actual call sites and
    storage providers of the instantiated nominal types. -/
theorem originGrants_iff (h : originGrants p = .ok table) :
    grant ∈ table.getD worker [] ↔ Requires p worker grant :=
  Symbols.analyze (fun _ _ _ ok => describes ok) h

theorem Direct.trusted {p : Checked} (allow : Exports.Authorized p grants) (hq : q ∈ p.procs)
    (origin : Direct p q label) : label ∈ grants := by
  rcases origin with leaf | ⟨r,a,owns,host,rfl⟩
  · have picked := allow.leaves q hq
    cases e : q.decl.nativeLeaf with
    | none => simp [Provider,e] at leaf
    | some w =>
      cases w <;> simp only [Provider,Exports.LeafGrants,e] at leaf picked
      all_goals first
        | exact picked label leaf
        | subst label; exact picked
        | subst label; exact allow.foreign q hq _ (by rw [Proc.foreignSymbol,e])
  · exact Storage.trusted allow.storage hq owns host

theorem Requires.trusted (allow : Exports.Authorized p grants) (need : Requires p worker grant) : grant ∈ grants := by
  obtain ⟨q,m,own⟩ := Symbols.Requires.origin need
  exact Direct.trusted allow m own

theorem site (allow : Exports.Authorized p grants) (member : q ∈ p.procs) :
    ∃ row, grantSite (StorageProvider.required? p.records) q = .ok row := by
  obtain ⟨_,used,_⟩ := Storage.authorized allow.storage member
  unfold Storage.required Storage.slots at used
  simp only [grantSite,pure,Except.pure,used,bind,Except.bind]
  exact ⟨_,rfl⟩

/-- Whole-program authorization suffices for every selected worker's
    complete published inventory. It also establishes that the per-body
    searches terminate, by restricting the program-wide storage search. -/
theorem authorized (allow : Exports.Authorized p grants) :
    ∃ table, originGrants p = .ok table ∧ ∀ worker, table.getD worker [] ⊆ grants := by
  have ok : ∃ table, originGrants p = .ok table := by
    apply (Dependencies.analyzeM_ok _).mpr
    exact fun _ m => site allow m
  obtain ⟨table,done⟩ := ok
  exact ⟨table,done,fun _ {_} m => Requires.trusted allow ((originGrants_iff done).mp m)⟩

end ViveProofs.Packages.Grants
