-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Observed

/-! VC-017/019. For a projection of ordinary, unoptimized source
    workers, the old contact list identifies the opaque ABIs to compare.
    Full bodies and inline host headers reproduce from the source. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Receipts (source)
open HostRecipe (root)
open Instances (concrete)

structure Request (p : Checked) (es : List Export) (out : LinkPlan) (s : Selection) : Prop where
  anchors : s.roots ⊆ out.reads
  hosts : Visible p es (some s)
  objects : Covers p s
  boundaries : Slice.Equivalent s.boundaries (Slice.objectNames out)
  banks : Slice.Equivalent s.bankRoots out.bankRoots

structure Contacts (l r : Placement) (es : List Export) (out : LinkPlan) (selected : List String) : Prop where
  imports : ∀ n u, (n,u) ∈ out.uses → n ∈ selected → ∀ k ∈ u.boundaries, Receipts.contact l k = Receipts.contact r k
  installed : ∀ e ∈ l.hosts es, e.symbol ∈ selected → (source l (root l e)).decl.nativeLeaf.isSome →
    (l.facts.read (root l e)).effects = (r.facts.read (root l e)).effects

def Local (l : Placement) (es : List Export) (out : LinkPlan) (names : List String) :=
  (∀ n u, (n,u) ∈ out.uses → n ∈ names → u.boundaries = []) ∧
  (∀ e ∈ l.hosts es, e.symbol ∈ names → (source l (root l e)).decl.nativeLeaf = none)

theorem Local.contacts (h : Local l es out ns) : Contacts l r es out ns := by
  constructor
  · intro n u key name _ hit
    rw [h.1 n u key name] at hit
    cases hit
  · intro e m n some_
    rw [h.2 _ m n] at some_
    cases some_

/-- For a kept symbol, the original exports determine local placement even
    when a new set of anchors omits other workers. -/
private theorem local_root (h : Layout.Derived l p es trust sums obj pub mode sel)
    (plain : l.workers.named = []) (kept : Kept l n) :
    l.localRoots.contains n ↔ ∃ e ∈ es, e.localBodies ∧
      ∃ q, p.findProc? e.name = some q ∧ workerSymbol p.records q (concrete e.name) = n := by
  rw [h.localRoots,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap]
  constructor
  · rintro ⟨e,mem,hit⟩
    split at hit
    · exact ⟨e,mem,by assumption,(binding_key h plain kept _).mp hit⟩
    · cases hit
  · rintro ⟨e,mem,chosen,key⟩
    exact ⟨e,mem,by rw [if_pos chosen]; exact (binding_key h plain kept _).mpr key⟩

variable {l r : Placement} {o : RecipeOptions}
variable (old : Plans.Certificate p es trust ⟨o,obj,pub,mode,none⟩ out l ws hs)
    (plain : l.workers.named = []) (mono : Resolution.Concrete p) (ask : Request p es out s)
    (raw : p.residentEdits = []) (off : o.optimize = false)
include old plain mono ask

theorem requested_placement :
    ∃ r, Placement.prepare p es trust ⟨o,obj,pub,mode,some s⟩ = .ok r ∧ Subgraph l r ∧ Receipts.Available r s := by
  have sub : rootsFor (some s) es ⊆ l.workers.reads := old.units.sources ▸ ask.anchors
  obtain ⟨r,run⟩ := preflight old.layout plain mono sub ask.hosts (o := o) (connections := obj)
    (archive := pub) (standalone := mode)
  have sub_ := subgraph old.layout plain mono sub run
  exact ⟨r,run,sub_,(covers_iff (Layout.derived run) sub_.reused).mpr ask.objects⟩

include raw off

theorem retains (prep : Placement.prepare p es trust ⟨o,obj,pub,mode,some s⟩ = .ok r)
    (same : Contacts l r es out s.selected) : Receipts.Retained l r es out s.selected := by
  obtain ⟨_,ready,small,cov⟩ := requested_placement old plain mono ask
  cases Except.ok.inj (ready.symm.trans prep)
  have next := Layout.derived prep
  have covered {n used} (req : n ∈ s.selected) (m : (n,used) ∈ out.uses) := inside old plain next small mono raw off
    ask.boundaries cov req m
  have policy_ {n} (hit : Kept r n) := policy old.layout plain next small mono (bankRoots old next ask.banks) hit
  refine ⟨records old.layout plain next small,?_,?_,?_⟩
  · intro n used chosen m
    obtain ⟨a,b⟩ := residents old.layout plain next small raw
    have initial := old.prepared
    have disabled : o.inlineCalls = false := by simp [RecipeOptions.inlineCalls,off]
    have image : l.images = r.images := (Layout.images_disabled disabled initial).trans (Layout.images_disabled disabled prep).symm
    exact ⟨by simp [Receipts.kept,a,b],fun k h => boundaries old next ask.boundaries (covered chosen m k h),
      fun _ h => small.body (covered chosen m _ (.inl h)),same.imports n used m chosen,fun _ _ => by rw [image]⟩
  · exact fun _ chosen m => policy_ (start old ask.boundaries cov chosen m)
  · intro e used chosen rec hosted
    obtain ⟨eq,here⟩ := hostRoot old plain next small mono hosted chosen
    refine ⟨eq,policy_ here,same.installed e hosted chosen,fun _ => ⟨?_,old.layout.policy.trans next.policy.symm,?_,?_⟩⟩
    · intro n live
      exact Kept.headerName old.layout e n (small.packed.subset ((follows old plain next small mono raw).header here live))
    · intro k h
      have kept := covered chosen rec k (.inl h)
      have locals := Bool.eq_iff_iff.mpr ((local_root old.layout plain (small.packed.subset kept)).trans
        (local_root next small.reused kept).symm)
      have body : Body.pack l.workers.byName[k]! = Body.pack r.workers.byName[k]! := small.body kept
      obtain ⟨a,b⟩ := residents old.layout plain next small raw
      simp only [Placement.storeWorker,locals,old.layout.editors,next.editors,Layout.editors,a,b]
      generalize l.workers.byName[k]! = x, r.workers.byName[k]! = y at body ⊢
      have decl : x.decl = y.decl := congrArg Body.decl body
      have code : x.code = y.code := congrArg Body.code body
      rcases x with ⟨_,⟨_,_⟩,_⟩
      rcases y with ⟨_,⟨_,_⟩,_⟩
      cases decl; cases code; rfl
    · intro k h
      rw [flags old.layout plain next small mono (covered chosen rec k (.inl h))]

omit old plain mono ask raw off in
/-- A slice of a monomorphic plan can reanchor at any old read.
    It reproduces the selected recipes and receipts when their local
    opaque contacts agree. The anchors must cover the selected units. -/
theorem replay {req : LinkRequest} (history : Resolution.Grounded inputs units)
    (linked : link units = .ok p) (raw : p.residentEdits = []) (full : req.compile units = .ok out)
    (plain : out.specialized = false) (all : req.selection = none) (off : req.optimize = false)
    (prior : Receipts.before req units = .ok l) (ask : Request p req.exports out s) :
    ∃ r, Receipts.before (Receipts.pick req s) units = .ok r ∧ Subgraph l r ∧
      (Contacts l r req.exports out s.selected → ∃ result, (Receipts.pick req s).compile units = .ok result ∧
        Receipts.Payloads (Slice.select s.selected out) result) := by
  obtain ⟨_,setup,done⟩ := Result.bind_ok full
  cases Except.ok.inj (setup.symm.trans linked)
  obtain ⟨v,prepared,done⟩ := Result.bind_ok done
  have init : Receipts.before req units = .ok v := by rw [Receipts.before,linked]; exact prepared
  cases Except.ok.inj (init.symm.trans prior)
  obtain ⟨ws,hs,plan⟩ := Products.linked done
  have empty : l.workers.named = [] := by simpa [plan.specialized] using plain
  rw [LinkRequest.config,all] at prepared
  have old : Plans.Certificate p req.exports req.trusted {req.config units with selection := none} out l ws hs := ⟨prepared,plan⟩
  have mono := history.concrete linked
  obtain ⟨r,ready,small,cov⟩ := requested_placement old empty mono ask
  have next : Receipts.before (Receipts.pick req s) units = .ok r := by rw [Receipts.before,linked]; exact ready
  exact ⟨r,next,small,fun contacts => Receipts.unoptimized full all off prior next ask.boundaries cov
    (retains old empty mono ask raw off ready contacts)⟩

omit old plain mono ask raw off in
/-- With no opaque contacts, projection needs only the selection and
    the original source graph. -/
theorem local_units {req : LinkRequest} (history : Resolution.Grounded inputs units)
    (linked : link units = .ok p) (raw : p.residentEdits = []) (full : req.compile units = .ok out)
    (plain : out.specialized = false) (all : req.selection = none) (off : req.optimize = false)
    (prior : Receipts.before req units = .ok l) (ask : Request p req.exports out s)
    (closed_ : Local l req.exports out s.selected) :
    ∃ result, (Receipts.pick req s).compile units = .ok result ∧ Receipts.Payloads (Slice.select s.selected out) result := by
  obtain ⟨_,_,_,done⟩ := replay history linked raw full plain all off prior ask
  exact done closed_.contacts

end ViveProofs.Packages.Reselection
