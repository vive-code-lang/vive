-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Retained.Bounds

/-! Producer and object-linking guarantees for the language-level
    read-only ABI, including typed header arity and its canonical order. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs (Distinct)

def pendingReads (g : Checked) (m : Member) : Bool :=
  m.body.any (fun b => !b.decl.params.isEmpty) && (externalBindings (callbackGraph g)).contains m.signature.name

def Reads (g : Checked) (m : Member) :=
  ∃ q, g.findProc? m.signature.name = some q ∧
    m.abi.readOnly = Publication.policyReads g m.signature.name (pendingReads g m) id (checkedPositions g q)

theorem Reads.position (has_ : Reads g m) (read : g.findProc? m.signature.name = some q) :
    i ∈ m.abi.readOnly ↔ (Enabled q i ∧ ScalarInputs.acceptsReadOnly g q i) ∧
      (pendingReads g m → unconditionalInput (p := g) {} m.signature.name i) := by
  obtain ⟨_,e,eq⟩ := has_
  cases Option.some.inj (e.symm.trans read)
  rw [eq,Publication.mem_policyReads,checked_iff]
  rfl

theorem describes (h : Publication.Describes p g deps flag src q quiet used m)
    (n : Distinct g) (read : g.findProc? src.name = some r) : Reads g m := by
  have name : m.signature.name = src.name := by rw [h.signature,Publication.mark]; split <;> rfl
  have same : g.proceduresByName[src.name]! = r := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,Typing.Contracts.indexed,read]; rfl
  have pending : pendingReads g m = Publication.unbound g q src.name := by
    rw [pendingReads,h.body,name]
    cases flag <;> rfl
  exact ⟨r,name.symm ▸ read,by rw [h.abi.readOnly,name,pending,same,h.abi.retained,shortcut n read]⟩

theorem Reads.fits (seen : Reads g m) (frame : Captured g m) : Fits m.signature m.abi := by
  obtain ⟨q,read,same⟩ := frame.1
  intro i hit
  obtain ⟨⟨_,slot,_⟩,_⟩ := ((seen.position read).mp hit).1
  exact same.1 ▸ (List.getElem?_eq_some_iff.mp slot).1

theorem Reads.sized (seen : Reads g m) (frame : Captured g m) (eligible : Attached m.signature) : Sized m :=
  ⟨seen.fits frame,fun _ h => (frame.2 _ h).attached eligible⟩

theorem captured_reads (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    ∃ snap graph combined, coalesce deps = .ok combined ∧ Distinct graph ∧
      Publication.Published snap graph [combined] hidden product.image.members ∧
      ∀ m ∈ product.image.members, Reads graph m ∧ Captured graph m := by
  obtain ⟨u,_,_,_,s,g,accepted,_,_,_,_,_,_,old,new,pub,static_⟩ := Memo.admitted ran
  refine ⟨s,g,u,accepted,new,pub,fun m hit => ?_⟩
  obtain ⟨r,_,desc,rec⟩ := static_ m hit
  have head := captured old pub.selected rec desc
  obtain ⟨_,read,_⟩ := head.1
  rw [desc.name] at read
  exact ⟨describes desc new read,head⟩

/-- The producer always advertises valid positions on its native
    ABI, including when the provider later omits its checked body. -/
theorem offers (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    ∀ m ∈ product.image.members, Fits m.signature m.abi ∧ (Attached m.signature → Sized m) := by
  obtain ⟨_,_,_,_,_,_,read⟩ := captured_reads ran
  intro m hit
  obtain ⟨claim,view⟩ := read m hit
  exact ⟨claim.fits view,claim.sized view⟩

theorem updated_reads (ran : refresh image deps = .ok result) :
    ∃ p g, Publication.Refreshed image result deps p g ∧ ∀ m ∈ result.members, Reads g m := by
  obtain ⟨p,g,h⟩ := Publication.refreshed ran
  have original := linked h.linked
  have d := publication original h.selected
  refine ⟨p,g,h,fun m mem => ?_⟩
  obtain ⟨prior,_,_,look,src⟩ := h.inputs m mem
  obtain ⟨_,read,_⟩ := keeps original h.selected _ _ look
  exact describes src d read

def readPositions (b : Boundary) := (Inputs.Scalar.provider? b.body.decl).map (·.readOnly)

def promisedRead (g : Checked) (q : CheckedProc) :=
  if (suppliedLeaf g.records q.decl).isSome then (Inputs.Scalar.provider? q.decl).map (·.readOnly) else some (checkedPositions g q)

theorem boundary_read (h : Layout.Derived l p es trust sums obj pub mode sel) (d : Distinct l.workers.graph)
    (read : l.workers.graph.findProc? k = some q) :
    readPositions (l.facts.read k) = promisedRead l.workers.graph q := by
  obtain ⟨_,_,b⟩ := h.sources
  have pos : l.workers.byName[k]! = q := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,b.lookup,Typing.Contracts.indexed,read]; rfl
  obtain ⟨_,_,get⟩ := h.facts
  cases e : suppliedLeaf l.workers.graph.records q.decl
  · obtain ⟨abi,t,eq⟩ := (get k).defined (by rw [pos,e])
    rw [promisedRead,e,readPositions,eq]
    change some abi.readOnly = some (checkedPositions _ _)
    rw [t.readOnly,pos,t.retained,shortcut d read]
  · have eq := (get k).installed (by rw [pos,e]; rfl)
    rw [promisedRead,e,readPositions,eq,pos]
    rfl

theorem checked_of_shared (s : Inputs.Agreement g v) (a : Inputs.Uniform g) (b : Inputs.Uniform v)
    (records : g.records = v.records) (x : g.findProc? n = some q) (y : v.findProc? n = some r) :
    promisedRead g q = promisedRead v r := by
  have same := s.body n q r x y
  simp only [promisedRead,records,checkedPositions,same.1,s.decision a b x y]

/-- Both independently planned objects implement the same retained
    and read-only ABI for every shared symbol. Imported read masks
    are assumed to name positions of their own supplied worker. -/
theorem emitted_reads {old new : LinkRequest} (history : Resolution.Grounded inputs units) (providers : Supplied units)
    (prior : old.compile units = .ok before) (current : new.compile units = .ok after)
    (left : before.specialized = false) (right : after.specialized = false)
    (x : (n,m) ∈ before.facts) (y : (n,k) ∈ after.facts) :
    positions m = positions k ∧ readPositions m = readPositions k := by
  refine ⟨emitted history prior current left right x y,?_⟩
  obtain ⟨p,l,_,_,link_,a⟩ := Plans.compiled prior
  obtain ⟨v,r,_,_,read,b⟩ := Plans.compiled current
  cases Except.ok.inj (link_.symm.trans read)
  obtain ⟨u,rfl⟩ := a.fact.mp x
  obtain ⟨w,rfl⟩ := b.fact.mp y
  obtain ⟨_,x⟩ := a.layout.installed (a.worker_request.mp u)
  obtain ⟨_,y⟩ := b.layout.installed (b.worker_request.mp w)
  obtain ⟨_,_,first⟩ := a.layout.sources
  obtain ⟨_,_,next⟩ := b.layout.sources
  have l_ : l.workers.named = [] := by simpa [a.units.specialized] using left
  have r_ : r.workers.named = [] := by simpa [b.units.specialized] using right
  have good := providers.bounded link_
  have same := agreement first l_ next r_ (history.concrete link_)
  rw [boundary_read a.layout same.source x,boundary_read b.layout same.target y]
  have records := (Reselection.schema first l_).1.trans (Reselection.schema next r_).1.symm
  exact checked_of_shared same (uniform first l_ good) (uniform next r_ good) records x y

end ViveProofs.Packages.Retained
