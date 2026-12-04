-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Lineage

/-! For dependency-ordered manifests, every returned failure originates in a package check at the exact active overlay of this refresh. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

def AvailableBefore (seen : List String) (s : PackageInput) :=
  ∀ k ∈ s.dependencies, k ∈ seen

def ProvidersFirst (seen : List String) : List PackageInput → Prop
  | [] => True
  | s :: xs => AvailableBefore seen s ∧ ProvidersFirst (seen ++ [identity s]) xs

def Current (texts : Overlay) (c : Option String) (init : Cache) (u : IO.RealWorld) (past : List PackageInput)
    (cache : Cache) (v : IO.RealWorld) (key : String) (value : Image) :=
  ∀ msg, value = .error msg → ∃ owner, ∃ issue : Complaint owner texts msg, Lineage issue c init u past cache v key

def Covered (texts : Overlay) (c : Option String) (init : Cache) (u : IO.RealWorld) (past : List PackageInput)
    (cache : Cache) (v : IO.RealWorld) :=
  ∀ k ∈ past.map identity, ∃ result, cache.2[k]? = some result ∧ Current texts c init u past cache v k result

theorem Review.current (prior : Sequence texts c past init u tab v) (step : Review texts spec tab.2 v value w)
    (due : ¬skip c spec tab) (needs : AvailableBefore (past.map identity) spec)
    (covered : Covered texts c init u past tab v) :
    Current texts c init u (past ++ [spec]) (update spec tab value) w (identity spec) value := by
  intro msg eq
  cases eq
  cases step with
  | rejected ready fail loc =>
    exact ⟨_,⟨tab.2,_,v,_,w,_,gather_ok.mp ready,fail,loc⟩,.issued prior rfl due⟩
  | blocked err =>
    obtain ⟨i,k,b⟩ := gather_error.mp err
    obtain ⟨_,hit,cause⟩ := covered k (needs k (List.mem_of_getElem? b.name_))
    rcases b.cause with ⟨bad,_⟩|bad
    · cases hit.symm.trans bad
    obtain ⟨_,issue,line⟩ := cause _ (Option.some.inj (hit.symm.trans bad))
    exact ⟨_,issue,.propagated line due b⟩

theorem old_image (skip_ : skip c spec cache) : ∃ img, cache.2[identity spec]? = some (.ok img) := by
  unfold skip earlier at skip_
  unfold identity
  cases got : cache.2[spec.request.identity]? <;> rw [got] at skip_
  · contradiction
  rename_i value
  cases value
  · contradiction
  · exact ⟨_,rfl⟩

theorem Change.untouched (step : Change texts c spec tab v next_ w) (other : identity spec ≠ key) :
    next_.2[key]? = tab.2[key]? := by
  unfold identity at other
  cases step with
  | retained => rfl
  | inspected => simp [update,Std.HashMap.getElem?_insert,other]

theorem Change.covered (h : Change texts c spec tab v next_ w) (past_ : Sequence texts c past init u tab v)
    (needs : AvailableBefore (past.map identity) spec) (before_ : Covered texts c init u past tab v) :
    Covered texts c init u (past ++ [spec]) next_ w := by
  intro k hit
  by_cases key : identity spec = k
  · subst k
    cases h with
    | retained quiet =>
      obtain ⟨img,src⟩ := old_image quiet
      exact ⟨_,src,fun _ bad => by cases bad⟩
    | inspected due result =>
      exact ⟨_,Std.HashMap.getElem?_insert_self,result.current past_ due needs before_⟩
  have known : k ∈ past.map identity := by simpa [Ne.symm key] using hit
  obtain ⟨val,found,valid⟩ := before_ k known
  refine ⟨_,(h.untouched key).trans found,?_⟩
  intro msg bad
  obtain ⟨_,issue,line⟩ := valid _ bad
  exact ⟨_,issue,.passed line key h⟩

theorem Sequence.covered (seq : Sequence texts c xs start v final_ w) (past_ : Sequence texts c past init u start v)
    (ordered : ProvidersFirst (past.map identity) xs) (before_ : Covered texts c init u past start v) :
    Covered texts c init u (past ++ xs) final_ w := by
  induction seq generalizing past with
  | done => simpa using before_
  | next one rest ih =>
    have head := one.covered past_ ordered.1 before_
    have tail := ih (past_.snoc one) (by simpa using ordered.2) head
    simpa using tail

/-- The issuing check, exact IO worlds and propagation path through a
    manifest that places every provider ahead of its consumers. This
    refers to one refresh of an arbitrary prior image table. -/
structure Source (p : Project) (texts : Overlay) (c : Option String) (u : IO.RealWorld)
    (out : Project) (v : IO.RealWorld) (id msg : String) where
  state : Cache
  owner : PackageInput
  issue : Complaint owner texts msg
  final_ : out = {p with images := state.2}
  path : Lineage issue c (initial p) u p.packages.toList state v id

theorem Source.outputs {id : String} (site : Source p texts c u out v id msg) :
    Returned (Project.refresh p texts c) u out v ∧ out.images[id]? = some (.error msg) := by
  refine ⟨refresh_iff.mpr ⟨_,site.path.sequence,site.final_⟩,?_⟩
  have hit := site.path.read
  have images := congrArg Project.images site.final_
  rw [images]
  exact hit

theorem origin_iff {p : Project} (order : ProvidersFirst [] p.packages.toList) (member : spec ∈ p.packages) :
    Returned (Project.refresh p texts c) u out v ∧ out.images[identity spec]? = some (.error msg) ↔
      Nonempty (Source p texts c u out v (identity spec) msg) := by
  constructor
  · rintro ⟨read,err⟩
    obtain ⟨cache,seq,rfl⟩ := refresh_iff.mp read
    have known := seq.covered .done order (by simp [Covered])
    obtain ⟨_,found,cert⟩ := known (identity spec) (List.mem_map.mpr ⟨spec,Array.mem_toList.mpr member,rfl⟩)
    obtain ⟨_,issue,path⟩ := cert _ (Option.some.inj (found.symm.trans err))
    exact ⟨⟨cache,_,issue,rfl,path⟩⟩
  · rintro ⟨site⟩; exact site.outputs

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
