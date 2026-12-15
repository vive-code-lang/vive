-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Through
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Reply
import Vive.Compiler.Correspondence.Framed.Publications

/-! Reading an indexed resident path on the actual serial machine.
    A prefix can reach an individual index or the final field copy.
    Both carry the path back to its original named receiver. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order.Serial (Entry Stack Visit)

namespace Indexed.Residents

def Visiting (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (ks : List Machine.Continuation) (v : Visit σ) (site : Query) (r : Request) (x : Index) :=
  ∃ (earlier : List (Sample σ)) (later : List Index) (root : Reference.Value) (a : Attempt σ),
    earlier.map Sample.input ++ x::later = r.indices ∧ Samples p policy oracle worker (earlier++[a.sample x]) ∧
    Parent site p policy oracle worker (earlier.head?.getD (a.sample x)).visit root ∧
    Selects p.graph.records worker.proc.decl.layoutSite r.ty root (earlier.map Sample.step) a.ty (material a.raw) ∧
    AtCell p policy oracle worker ks v x a

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {v : Visit σ} {x : Index}

theorem Located.at_index (loc : Located site p worker.proc r) (mem : x ∈ r.indices)
    (typed : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker x.value.ready) : Visiting p policy oracle worker ks v site r x := by
  have width : Width worker := now.active.actual.size.symm.trans (typed.current saved now.active).width
  obtain ⟨old,raw,a,parent,read,cmd⟩ := loc.route.index mem typed saved now
  obtain ⟨earlier,later,origin,order,seen,pick⟩ := read.split
  refine ⟨earlier,later,material raw,a,order,seen,?_,pick,cmd⟩
  rw [origin]
  exact loc.receiver.parent width read.firstVisit parent

def Observing (site : Query) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (ks : List Machine.Continuation) (v : Visit σ) (pc : Nat) :=
  ∃ r, Located site p worker.proc r ∧
    (∀ i ∈ r.indices, i.value.ready = pc → Visiting p policy oracle worker ks v site r i) ∧
    (r.stop = pc → ∃ sel item run, Lookup site p policy oracle worker ks v r sel item run)

theorem Query.Valid.observing {site : Query} (ok : site.Valid p worker.proc) (typed : Typed p.graph policy oracle root)
    (saved : Stack p.graph policy oracle root worker ks) (now : v.here p policy oracle worker pc) :
    Observing site p policy oracle worker ks v pc := by
  obtain ⟨r,loc⟩ := ok
  exact ⟨r,loc,fun _ mem eq => loc.at_index mem typed saved (eq.symm ▸ now),fun eq => loc.loaded typed saved (eq.symm ▸ now)⟩

end Indexed.Residents

theorem Body.Properties.serial_resident {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    b.AtPrefix prefix_ fun p entry visit i =>
      ∀ x ∈ prog.residentReads.toList, Indexed.Residents.Observing x p policy oracle entry ks visit i :=
  b.observe typed prefix_ fun saved now x hx =>
    (claims.residents prog program x hx).observing typed saved now

end Vive.Compiler.Correspondence.Framed
