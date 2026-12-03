-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Primitive
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Route

namespace Vive.Core.Reference.Ownership.Arena.Linear
open Interleaving
open Machine

variable {c : Arena.Certificate src p entry} {i : Nat} {inputs : Slots} {root : CheckedProc}

def Registered (c : Arena.Certificate src p entry) (q : CheckedProc) :=
  Hosted.Registered p c.names q ∧ q.decl.nativeLeaf.isNone

theorem registration (law : Certificate c) (start : Began c root args)
    (ks : Provider.SavedPath p policy supplied root init proc first stack) : Registered c proc :=
  ⟨Hosted.stays law.control start.proc ks,by simpa using Hosted.plain start.body ks⟩

theorem registered (law : Certificate c) (h : Active c policy q args a supply) : Registered c a.frame.proc :=
  let ⟨_,saved,_⟩ := h.past
  registration law h.start saved

theorem Certificate.localSlots (law : Certificate c) (here : Registered c q) : Local p.records q.decl :=
  let ⟨_,_,accepted⟩ := law.body q here.1 here.2
  accepted.1

theorem Certificate.site (law : Certificate c) (here : Registered c q) (ins : q.code[i]? = some op) :
    connected p law.issuers q i op := by
  obtain ⟨_,_,accepted⟩ := law.body q here.1 here.2
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp ins
  exact (accepted.2 ⟨_,inside⟩).1

theorem Certificate.route (law : Certificate c) (here : Registered c q)
    (site : q.code[i]? = some (.step (.call name ts xs ws) y z)) (found : p.findProc? name = some child) :
    Route law.issuers q.decl child.decl xs ws := by
  have proof := law.site here site
  simpa only [connected,found,Option.any_some,decide_eq_true_eq] using proof

theorem Certificate.operation (law : Certificate c) (h : Active c policy q inputs a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    ∃ args row, FrameOccupancy.Composition.Matches p.records args row a.frame.slots ∧
      SafeOp p law.issuers law.ty a.frame.proc.decl row op := by
  obtain ⟨registered_,plain⟩ := registered law h
  obtain ⟨_,flow,ok⟩ := law.body _ registered_ plain
  obtain ⟨args,⟨rows,info,point⟩,_⟩ := h.now
  cases Except.ok.inj (flow.symm.trans info.flow)
  obtain ⟨bound,ins⟩ := Array.getElem?_eq_some_iff.mp site
  have known := (ok.2 ⟨_,bound⟩).2 (point.matched.realizes.size_eq.trans point.width)
  refine ⟨_,_,point.matched,?_⟩
  simpa [ins,safe] using known

theorem Certificate.fork (law : Certificate c) (here : Registered c q) (site : Parallel.site q i = .ok gate)
    (lf : findProc p gate.left.name = .ok l) (rf : findProc p gate.right.name = .ok r) :
    Route law.issuers q.decl l.decl gate.left.slots [] ∧ Route law.issuers q.decl r.decl gate.right.slots [] ∧
      l.decl.name ∉ law.issuers ∧ r.decl.name ∉ law.issuers := by
  obtain ⟨_,launch,⟨_,callL⟩,⟨_,callR,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  refine ⟨law.route here callL (Hosted.found lf),law.route here callR (Hosted.found rf),?_⟩
  have gates := law.site here launch
  have nameL : l.decl.name = gate.left.name := by simpa using List.find?_some (procedure lf)
  have nameR : r.decl.name = gate.right.name := by simpa using List.find?_some (procedure rf)
  simpa [connected,site,nameL,nameR] using gates

def pile (ks : List Continuation) : Counts :=
  fun a k => weight (fun x => count x.caller.proc.decl x.caller.slots a k) ks

def worker (f : Frame) (ks : List Continuation) := plus (count f.proc.decl f.slots) (pile ks)

/-- A caller capable of creating an arena has no borrowed slots in
    its own callers. This is checked transitively on every call edge. -/
theorem Certificate.issuer (law : Certificate c) (start : Began c root args)
    (ks : Provider.SavedPath p policy supplied root init proc first stack)
    (issuer : proc.decl.name ∈ law.issuers) : root.decl.name ∈ law.issuers ∧ pile stack = nothing := by
  induction ks with
  | root => exact ⟨issuer,rfl⟩
  | push outer _ site _ hit _ ih =>
    have route := law.route (registration law start outer) site (Checked.findProc?_eq _ _ ▸ hit)
    obtain ⟨parent,empty_⟩ := route.1 issuer
    obtain ⟨root,clean⟩ := ih parent
    refine ⟨root,?_⟩
    funext a k
    simp only [pile,weight.cons,noSlots empty_,Nat.zero_add]
    exact congrFun (congrFun clean a) k

def Alone (names : List String) (d : Proc) (other : Counts) := d.name ∈ names → other = nothing

theorem Certificate.alone (law : Certificate c) (h : Active c policy root args a supply) (idle : Alone law.issuers root.decl other) :
    Alone law.issuers a.frame.proc.decl (plus (pile a.stack) other) := by
  intro own
  obtain ⟨_,saved,_⟩ := h.past
  obtain ⟨start,clear⟩ := law.issuer h.start saved own
  rw [clear,idle start]
  rfl

theorem Certificate.nonIssuer (law : Certificate c) (h : Active c policy root args a supply)
    (worker_ : root.decl.name ∉ law.issuers) : a.frame.proc.decl.name ∉ law.issuers := by
  obtain ⟨_,saved,_⟩ := h.past
  exact fun yes => worker_ (law.issuer h.start saved yes).1

end Vive.Core.Reference.Ownership.Arena.Linear
