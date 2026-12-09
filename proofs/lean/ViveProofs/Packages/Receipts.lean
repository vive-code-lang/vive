-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Copies
import ViveProofs.Packages.Receipts.Summaries
import ViveProofs.Packages.Receipts.Units

/-! VC-017/019. Project recipe payloads even if the request takes a
    different set of source roots. The new placement must cover every
    requested object and preserve its locally observed inputs. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package
open Slice (Equivalent)

variable {l r : Placement} {o : RecipeOptions} {s : Selection} {out : LinkPlan} {es : List Export}
  {p q : Checked} {trust : List String} {obj : Layout.Links} {pub : Layout.Names} {closed : Bool}

def Available (r : Placement) (s : Selection) :=
  ∀ n ∈ s.boundaries, n ∈ s.selected → n ∈ r.workers.byName

theorem current (h : Layout.Derived r q es trust sums obj pub closed (some s)) (cover : Available r s) :
    n ∈ r.entries ↔ n ∈ s.boundaries ∧ n ∈ s.selected := by
  rw [h.selected]
  constructor
  · rintro ⟨⟨_,_,hit⟩,m⟩; exact ⟨hit,m⟩
  · rintro ⟨hit,m⟩
    have valid := cover n hit m
    exact ⟨⟨r.workers.byName[n],Std.HashMap.getElem?_eq_some_getElem,hit⟩,m⟩

theorem listed (old : Plans.Certificate p es trust o obj pub closed none out l ws hs) :
    Equivalent (Slice.objectNames out) l.entries := by
  intro n
  rw [←old.worker_request]
  simp [Slice.objectNames,Plans.Worker,and_assoc]

theorem assembled (old : Plans.Certificate p es trust o obj pub closed none out l ws hs)
    (layout : Layout.Derived r q es trust sums obj pub closed (some s))
    (cover : Available r s) (boundary : Equivalent s.boundaries (Slice.objectNames out))
    (receipts : Unchanged l r es o out s.selected) :
    ∃ next, r.link es o = .ok next ∧ Payloads (Slice.select s.selected out) next := by
  have entries (n) := (boundary n).trans (listed old n)
  have wanted : Equivalent r.entries (Slice.trim l s.selected).entries := by
    intro n
    rw [current layout cover,entries]
    simp [Slice.trim,Slice.keep]
  exact receipts.link old.units (Context.layouts old.layout layout receipts.records) old.layout.mask layout.mask wanted

def before (request : LinkRequest) (units : List Vive.Compiler.Package.Unit) : Result Placement := do
  let p ← Vive.Compiler.Package.link units
  Placement.prepare p request.exports request.trusted (request.options units).summaries (.ofList request.objectCalls)
    (.ofList request.archiveWorkers) request.closed request.selection (request.options units).separate (request.options units).inlineCalls

theorem run (req : LinkRequest) (units : List Vive.Compiler.Package.Unit) :
    req.compile units = (before req units >>= fun l => l.link req.exports (req.options units)) := by
  unfold LinkRequest.compile LinkRequest.planLinked plan before
  rw [bind_assoc]

def pick (request : LinkRequest) (s : Selection) := {request with selection := some s}

theorem initial {req : LinkRequest} (orig : req.compile units = .ok out) :
    ∃ p l ws hs, before req units = .ok l ∧ Plans.Certificate p req.exports req.trusted (req.options units)
      (.ofList req.objectCalls) (.ofList req.archiveWorkers) req.closed req.selection out l ws hs := by
  rw [run] at orig
  obtain ⟨l,read,made⟩ := Result.bind_ok orig
  obtain ⟨p,_,init⟩ := Result.bind_ok read
  obtain ⟨ws,hs,payloads⟩ := Products.linked made
  exact ⟨p,l,ws,hs,read,init,payloads⟩

theorem for_keys {req : LinkRequest} (full : req.compile units = .ok out) (all : req.selection = none)
    (prior : before req units = .ok l) (next : before (pick req s) images = .ok r)
    (effects : Imported r (req.options units).summaries (req.options images).summaries)
    (boundary : Equivalent s.boundaries (Slice.objectNames out)) (cover : Available r s)
    (unchanged : Unchanged l r req.exports (req.options units) out s.selected) :
    ∃ result, (pick req s).compile images = .ok result ∧ Payloads (Slice.select s.selected out) result := by
  obtain ⟨p,l',ws,hs,init,old⟩ := initial full
  cases Except.ok.inj (init.symm.trans prior)
  rw [all] at old
  obtain ⟨q,_,fresh⟩ := Result.bind_ok next
  obtain ⟨v,ok,same⟩ := assembled old (Layout.derived fresh) cover boundary unchanged
  refine ⟨v,?_,same⟩
  rw [run,next]
  change r.link req.exports (req.options images) = _
  have opts : r.link req.exports (req.options units) = r.link req.exports (req.options images) := effects.link
  rw [←opts]; exact ok

/-- A host-only or archive build can select fewer roots and a subset
    of the old units. With the observed inputs at each chosen receipt,
    planning returns the same units and receipts in that subset. -/
theorem reduced {req : LinkRequest} (full : req.compile units = .ok out) (all : req.selection = none)
    (prior : before req units = .ok l) (next : before (pick req s) units = .ok r)
    (boundary : Equivalent s.boundaries (Slice.objectNames out)) (cover : Available r s)
    (unchanged : Unchanged l r req.exports (req.options units) out s.selected) :
    ∃ result, (pick req s).compile units = .ok result ∧ Payloads (Slice.select s.selected out) result :=
  for_keys full all prior next (fun _ _ _ => rfl) boundary cover unchanged

/-- Without optimization, the assumptions concern only the payloads
    at recorded keys, the calling conventions and the type schema.
    They permit arbitrary changes outside the selected translation units. -/
theorem unoptimized {req : LinkRequest} (full : req.compile units = .ok out)
    (all : req.selection = none) (ordinary : req.optimize = false)
    (prior : before req units = .ok l) (next : before (pick req s) units = .ok r)
    (boundary : Equivalent s.boundaries (Slice.objectNames out)) (cover : Available r s)
    (read : Retained l r req.exports out s.selected) :
    ∃ result, (pick req s).compile units = .ok result ∧ Payloads (Slice.select s.selected out) result :=
  reduced full all prior next boundary cover (read.plain ordinary)

end ViveProofs.Packages.Receipts
