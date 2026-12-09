-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Authority
import ViveProofs.Exports.Emission
import ViveProofs.Packages.Enumeration

/-!
# Exact authority for a public C function

A host chooses a list of trusted declaration origins. The selected
procedure table determines the required names. Once the body has a
valid preview, a request with sufficient authority emits the identical
complete product, independent of grant order, repetition and extras.
An insufficient list fails at its ordinary authorization check.
-/
namespace ViveProofs.Exports.Authority
open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Authority

private theorem leaves (p : CheckedProc) : leaf p ⊆ trusted ↔ LeafGrants trusted p := by
  unfold leaf LeafGrants
  cases p.decl.nativeLeaf with
  | none => simp
  | some t => cases t <;> simp [List.Subset] <;> rfl

private theorem origin (p : CheckedProc) : origins p ⊆ trusted ↔
    (∀ s, p.decl.foreignSymbol = some s → p.decl.origin ∈ trusted) ∧ LeafGrants trusted p := by
  simp only [←leaves,origins]
  cases p.decl.foreignSymbol <;> simp [List.Subset]

private theorem storage_iff (p : Checked) : StorageGrants trusted p ↔
    ∃ names, storage p = .ok names ∧ names ⊆ trusted := by
  unfold StorageGrants storage
  cases found : StorageProvider.required? p.records with
  | none => simp [pure,Except.pure]
  | some select =>
    cases taken : select (p.procs.flatMap fun q => q.decl.slots.map (·.ty)) with
    | error why => simp [taken,bind,Except.bind]
    | ok pairs =>
      simp only [Option.some.injEq,forall_eq',taken,Except.ok.injEq,exists_eq_left',pure_bind]
      simp [pure,Except.pure,bind,Except.bind]
      constructor
      · intro h s mem
        obtain ⟨r,a,got,host,rfl⟩ := hostOrigins_iff.mp mem
        exact h r a got host
      · exact fun h r a got host => h (hostOrigins_iff.mpr ⟨r,a,got,host,rfl⟩)

private theorem collected (procs : List CheckedProc) (names : List String) :
    (procs.flatMap origins ++ names).eraseDups ⊆ trusted ↔ (∀ q ∈ procs, origins q ⊆ trusted) ∧ names ⊆ trusted := by
  constructor
  · intro h
    have kept : procs.flatMap origins ++ names ⊆ trusted := fun x hx => h ((Packages.mem_eraseDups ..).mpr hx)
    exact ⟨fun _ hq _ hx => kept (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hq,hx⟩)),
      fun _ hx => kept (List.mem_append_right _ hx)⟩
  · rintro ⟨foreign_,policy⟩ x hx
    rcases List.mem_append.mp ((Packages.mem_eraseDups ..).mp hx) with from_ | extra
    · obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp from_
      exact foreign_ q hq hit
    · exact policy extra

theorem required_iff (p : Checked) (trusted : List String) :
    Authorized p trusted ↔ ∃ names, required p = .ok names ∧ names ⊆ trusted := by
  constructor
  · rintro ⟨f,a,l⟩
    obtain ⟨xs,got,held⟩ := (storage_iff p).mp a
    have known := (collected p.procs xs).mpr ⟨fun q h => (origin q).mpr ⟨f q h,l q h⟩,held⟩
    exact ⟨_,by rw [required,got]; rfl,known⟩
  · rintro ⟨xs,found,cover⟩
    unfold required at found
    cases read : storage p <;> rw [read] at found
    case error => cases found
    case ok names =>
      cases Except.ok.inj found
      obtain ⟨needs,supplied⟩ := (collected p.procs names).mp cover
      exact ⟨fun q h => ((origin q).mp (needs q h)).1, (storage_iff p).mpr ⟨_,read,supplied⟩,
        fun q h => ((origin q).mp (needs q h)).2⟩

theorem grants_iff (found : required p = .ok names) (trusted : List String) :
    names ⊆ trusted ↔ checkForeignOrigins p trusted = .ok () ∧ checkNativeOrigins p trusted = .ok () := by
  rw [←authorized_iff,required_iff,found]
  simp

variable {r : Request} {input graph : Checked} (v : Preview r input graph root)
  (selected : input.reachableNamed root = .ok (graph,names))
include selected

theorem replay (grants : List String) :
    (r.withGrants grants).emit input root = (checkForeignOrigins graph grants >>= fun _ =>
      checkNativeOrigins graph grants >>= fun _ => .ok v.product) := by
  have made := v.checked
  unfold Request.emit Vive.Compiler.exporter prepareExports at made ⊢
  simp only [Surface.RootSelection.reader_eq,ite_self,pure_bind,selected] at made ⊢
  change (checkForeignOrigins graph v.names >>= _) = .ok v.product at made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  change (checkForeignOrigins graph grants >>= _) = _
  cases checkForeignOrigins graph grants with
  | error _ => rfl
  | ok _ =>
    change (checkNativeOrigins graph grants >>= _) = _
    cases checkNativeOrigins graph grants with
    | error _ => rfl
    | ok _ => exact made

theorem issues_iff (given : List String) :
    (r.withGrants given).emit input root = .ok product ↔ v.names ⊆ given ∧ v.product = product := by
  rw [replay v selected,grants_iff v.needs]
  cases checkForeignOrigins graph given <;> cases checkNativeOrigins graph given <;> simp [bind,Except.bind]

theorem requested_iff : r.emit input root = .ok product ↔ v.names ⊆ r.options.trusted ∧ v.product = product :=
  issues_iff v selected r.options.trusted

theorem includes (required : v.names ⊆ given) : (r.withGrants given).emit input root = .ok v.product :=
  (issues_iff v selected given).mpr ⟨required,rfl⟩

theorem denied (missing : ¬v.names ⊆ given) : ∃ why, (r.withGrants given).emit input root = .error why := by
  cases made : (r.withGrants given).emit input root with
  | error e => exact ⟨e,rfl⟩
  | ok out => exact (missing ((issues_iff v selected given).mp made).1).elim

def transfer {predicate : Result Vive.C.Export → Sort u} (checked : predicate (.ok v.product))
    (required : v.names ⊆ given) : predicate ((r.withGrants given).emit input root) := by
  rw [includes v selected required]
  exact checked

omit selected in
theorem selected_iff (src : Surface.Selected input text catalog root) (ready : Preview r input src.graph root)
    (given : List String) : (r.withGrants given).emit input root = .ok product ↔ ready.names ⊆ given ∧ ready.product = product :=
  issues_iff ready src.reachableNamed given

end ViveProofs.Exports.Authority
