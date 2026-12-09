-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Plans

/-! Changing a native request's trust list preserves the entire link
    plan precisely when it covers the selected provider and storage
    grants. This applies to specialized bodies and generated helpers. -/
namespace ViveProofs.Packages.Authority
open Vive.Core Vive.Compiler.Package

variable {separate : Std.HashSet String}

def Necessary (p : Checked) (grant : String) := ∃ q ∈ p.procs, Grants.Direct p q grant

private theorem provider_grants (q : CheckedProc) (grants : List String)
    (ok : ∀ n, Grants.Provider q n → n ∈ grants) :
    (∀ symbol, q.decl.foreignSymbol = some symbol → q.decl.origin ∈ grants) ∧ Exports.LeafGrants grants q := by
  unfold Grants.Provider at ok
  unfold Proc.foreignSymbol Exports.LeafGrants
  cases e : q.decl.nativeLeaf with
  | none => simp
  | some v => cases v <;> simp_all

private theorem stored {qs : List CheckedProc} (m : Storage.Owns records (qs.flatMap Storage.slots) r a) :
    ∃ q ∈ qs, Storage.Owns records (Storage.slots q) r a := by
  have path {t} (h : Storage.Stored records (qs.flatMap Storage.slots) t) :
      ∃ q ∈ qs, Storage.Stored records (Storage.slots q) t := by
    unfold Storage.Stored at *
    induction h with
    | root hit =>
      obtain ⟨q,mem,used⟩ := List.mem_flatMap.mp hit
      exact ⟨q,mem,.root used⟩
    | step _ next mem ih =>
      obtain ⟨q,hq,prev⟩ := ih
      exact ⟨q,hq,.step prev next mem⟩
  obtain ⟨hr,ha,t,used,name⟩ := m
  obtain ⟨q,m,origin⟩ := path used
  exact ⟨q,m,hr,ha,t,origin,name⟩

theorem grants_iff {k g : Checked} (allow : Exports.Authorized g trusted)
    (rs : k.records = g.records) (sub : k.procs ⊆ g.procs) :
    Exports.Authorized k trust ↔ ∀ q ∈ k.procs, ∀ n, Grants.Direct k q n → n ∈ trust := by
  refine ⟨fun h q m _ d => d.trusted h m,?_⟩
  intro ok
  have host q m := provider_grants q trust (fun n h => ok q m n (.inl h))
  refine ⟨fun q m => (host q m).1,?_,fun q m => (host q m).2⟩
  intro select pick
  have picks : StorageProvider.required? g.records = some select := rs ▸ pick
  obtain ⟨xs,found,_⟩ := allow.storage _ picks
  have known : Storage.required k.records (g.procs.flatMap Storage.slots) = .ok xs := by
    unfold Storage.required
    rw [pick]
    exact found
  have slots : k.procs.flatMap Storage.slots ⊆ g.procs.flatMap Storage.slots := by
    intro _ hx
    obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨q,sub hq,hx⟩
  obtain ⟨ys,hit,_⟩ := Storage.subset slots known
  refine ⟨ys,by unfold Storage.required at hit; rw [pick] at hit; exact hit,?_⟩
  rintro ⟨r,a⟩ hy external
  obtain ⟨q,m,src⟩ := stored ((Storage.required_iff hit).mp hy)
  exact ok q m _ (.inr ⟨r,a,src,external,rfl⟩)

theorem authorized_iff {g : Checked} (allow : Exports.Authorized g trusted) :
    Exports.Authorized g trust ↔ ∀ n, Necessary g n → n ∈ trust := by
  rw [grants_iff allow rfl (List.Subset.refl g.procs)]
  constructor
  · rintro h _ ⟨q,m,use_⟩
    exact h q m _ use_
  · exact fun h q m n use_ => h n ⟨q,m,use_⟩

theorem renamed (index : WorkerIndex) (g : Checked) : Necessary (index.rename g) n ↔ Necessary g n := by
  constructor
  · rintro ⟨q,m,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨x,hx,h⟩
  · rintro ⟨q,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨q,m,rfl⟩,h⟩

/-- Varying authorized host grants affects admission only. If the new
    grants suffice, the result of assignment is identical. -/
theorem workers (ran : Workers.prepare p roots trusted archive = .ok w) :
    Workers.prepare p roots trust archive = .ok v ↔ v = w ∧ ∀ n, Necessary w.graph n → n ∈ trust := by
  obtain ⟨g,_,basis⟩ := NativeWorkers.basis ran
  have needs n : Necessary w.graph n ↔ Necessary g n := by rw [basis.renamed,renamed]
  simp only [needs,←authorized_iff basis.authorized]
  obtain ⟨f,n⟩ := (Exports.authorized_iff _ _).mp basis.authorized
  have same (ok : Exports.Authorized g trust) : Workers.prepare p roots trust archive = .ok w := by
    obtain ⟨fx,nx⟩ := (Exports.authorized_iff _ _).mp ok
    calc
      _ = Workers.prepare p roots trusted archive := by simp only [Workers.prepare,basis.selected,f,fx,n,nx,bind,Except.bind]
      _ = .ok w := ran
  constructor
  · intro ok
    obtain ⟨g',_,next⟩ := NativeWorkers.basis ok
    have hit := (Prod.mk.inj (Except.ok.inj (next.selected.symm.trans basis.selected))).1
    subst g'
    exact ⟨Except.ok.inj (ok.symm.trans (same next.authorized)),next.authorized⟩
  · rintro ⟨rfl,allowed⟩
    exact same allowed

private theorem continues {u : Result α} {f : α → Result β}
    (ran : f w = .ok out) (ok : ∀ v, u = .ok v ↔ v = w ∧ enabled) :
    (u >>= f) = .ok other ↔ other = out ∧ enabled := by
  constructor
  · intro hit
    obtain ⟨v,read,more⟩ := Result.bind_ok hit
    obtain ⟨rfl,allowed⟩ := (ok v).mp read
    exact ⟨Except.ok.inj (more.symm.trans ran),allowed⟩
  · rintro ⟨rfl,allow⟩
    rw [(ok _).mpr ⟨rfl,allow⟩]
    exact ran

theorem placement (ready : Workers.prepare p (rootsFor selection es) trusted archive = .ok w)
    (ran : Placement.prepare p es trusted sums objs archive closed selection separate shareRows = .ok l) :
    Placement.prepare p es trust sums objs archive closed selection separate shareRows = .ok k ↔
      k = l ∧ ∀ n, Necessary w.graph n → n ∈ trust := by
  unfold Placement.prepare at ran ⊢
  rw [ready] at ran
  exact continues ran (fun _ => workers ready)

/-- The least authority of a successful link is attached to exactly its
    materialized graph. Trust can be reduced, reordered or duplicated. -/
theorem planned (ran : plan p es trusted sums opt objs archive debug closed selection separate = .ok out) :
    ∃ w, Workers.prepare p (rootsFor selection es) trusted archive = .ok w ∧ ∀ trust other,
      plan p es trust sums opt objs archive debug closed selection separate = .ok other ↔
        other = out ∧ ∀ n, Necessary w.graph n → n ∈ trust := by
  obtain ⟨l,left,more⟩ := Result.bind_ok ran
  obtain ⟨w,ready,_⟩ := Result.bind_ok left
  exact ⟨w,ready,fun _ _ => continues more (fun _ => placement ready left)⟩

theorem compiled {req : LinkRequest} (ran : req.compile units = .ok out) :
    ∃ p w, link units = .ok p ∧
      Workers.prepare p (rootsFor req.selection req.exports) req.trusted (.ofList req.archiveWorkers) = .ok w ∧
      ∀ trust other, ({req with trusted := trust} : LinkRequest).compile units = .ok other ↔
        other = out ∧ ∀ n, Necessary w.graph n → n ∈ trust := by
  obtain ⟨p,linked,ready⟩ := Result.bind_ok ran
  obtain ⟨w,hit,exact_⟩ := planned ready
  refine ⟨p,w,linked,hit,fun trust other => ?_⟩
  unfold LinkRequest.compile
  rw [linked]
  exact exact_ trust other

/-- Enumerate the exact authority of the selected graph through the
    compiler's foreign and storage provider rows, including linked objects. -/
def inventory (g : Checked) : Result (List String) := do
  let rows ← g.procs.mapM (grantSite (StorageProvider.required? g.records))
  return (rows.flatMap (·.value)).eraseDups

theorem inventory_iff (allowed : Exports.Authorized g trusted) :
    ∃ required, inventory g = .ok required ∧ ∀ n, n ∈ required ↔ Necessary g n := by
  obtain ⟨rows,hit⟩ := mapM_exists.mpr (fun q m => Grants.site allowed (q := q) m)
  refine ⟨(rows.flatMap (·.value)).eraseDups,?_,fun n => ?_⟩
  · unfold inventory; rw [hit]; rfl
  rw [mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨r,mem,m⟩
    obtain ⟨q,inside,read⟩ := (mapM_iff hit).mp mem
    exact ⟨q,inside,((Grants.describes read).2.2 n).mp m⟩
  · rintro ⟨q,mem,offer⟩
    obtain ⟨r,read⟩ := Grants.site allowed mem
    exact ⟨r,(mapM_iff hit).mpr ⟨q,mem,read⟩,((Grants.describes read).2.2 n).mpr offer⟩

theorem minimum {req : LinkRequest} (ran : req.compile units = .ok out) :
    ∃ p w required, link units = .ok p ∧
      Workers.prepare p (rootsFor req.selection req.exports) req.trusted (.ofList req.archiveWorkers) = .ok w ∧
      inventory w.graph = .ok required ∧ (∀ n, n ∈ required ↔ Necessary w.graph n) ∧
      ∀ trust other, ({req with trusted := trust} : LinkRequest).compile units = .ok other ↔
        other = out ∧ required ⊆ trust := by
  obtain ⟨p,w,link_,sel,exact_⟩ := compiled ran
  obtain ⟨_,_,basis⟩ := NativeWorkers.basis sel
  obtain ⟨required,listed,all⟩ := inventory_iff basis.grants
  refine ⟨p,w,required,link_,sel,listed,all,fun trust other => ?_⟩
  rw [exact_]
  simp only [←all]
  exact Iff.rfl

end ViveProofs.Packages.Authority
