-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Installed

/-! VC-012/017. When the linker reuses source bodies, each issued
    object describes the features and grants reachable in its original
    source. Under separate cleanup names, its grant list is minimal for
    individual preparation. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Instances (concrete)

def Banked (p : Checked) (out : LinkPlan) (standalone : Bool) (name symbol : String) :=
  (standalone = false ∨ symbol ∈ out.bankRoots) ∧ Feature p name 0

def Runtime (p : Checked) (out : LinkPlan) (standalone : Bool) (name symbol : String) :=
  Banked p out standalone name symbol ∨ Feature p name 3

def Binding (p : Checked) (out : LinkPlan) (symbol name : String) (src : CheckedProc) :=
  name ∈ out.reads ∧ p.procedure name = .ok src ∧ symbol = workerSymbol p.records src (concrete name)

structure Import (p : Checked) (out : LinkPlan) (standalone : Bool) (symbol name : String) (abi : LinkedCall) : Prop where
  identity : abi.symbol = symbol
  fp : abi.fp ↔ Feature p name 1
  clobbersFP : abi.clobbersFP ↔ Feature p name 4
  workers : abi.parallel ↔ Feature p name 2
  banked : abi.banks ↔ Banked p out standalone name symbol
  ordered : Grants.Ordered abi.grants
  grants : SeparateCleanup p → ∀ grant, grant ∈ abi.grants ↔ Requires p [name] grant
  minimum : SeparateCleanup p → ∀ trust saved, (∃ w, Workers.prepare p [name] trust saved = .ok w) ↔ abi.grants ⊆ trust

structure Facts (p : Checked) (out : LinkPlan) (standalone : Bool) (symbol name : String) (src : CheckedProc) (b : Boundary) : Prop where
  source : Binding p out symbol name src
  flags : ∀ bit, b.flags.testBit bit ↔ Feature p name bit
  provided : (suppliedLeaf p.records src.decl).isSome → b.body.decl.nativeLeaf = src.decl.nativeLeaf
  imported : suppliedLeaf p.records src.decl = none →
    ∃ abi, b.body.decl.nativeLeaf = some (.linked abi) ∧ Import p out standalone symbol name abi

variable (h : Plans.Certificate p es trusted opts objects archive closed selection out l ws hs)
    (plain : out.specialized = false) (mono : Resolution.Concrete p)
include h plain

private theorem reused : l.workers.named = [] := by simpa [h.units.specialized] using plain

private theorem resolve (m : sym ∈ l.entries) :
    ∃ n src, Binding p out sym n src ∧ l.workers.root n = sym ∧
      l.workers.byName[sym]!.decl.nativeLeaf = src.decl.nativeLeaf ∧
      suppliedLeaf l.workers.graph.records l.workers.byName[sym]!.decl = suppliedLeaf p.records src.decl := by
  obtain ⟨q,read⟩ := h.layout.installed m
  obtain ⟨_,_,b⟩ := h.layout.sources
  have empty := reused h plain
  obtain ⟨a,ma,live,id_,rfl⟩ := origin b empty read
  refine ⟨a.decl.name,a,⟨h.units.sources ▸ live,((original (selected b empty)).mp ma).2,id_.symm.trans (assignment b empty ma).1⟩,id_,?_⟩
  rw [Std.HashMap.getElem!_eq_get!_getElem?,b.lookup,Typing.Contracts.indexed,read,(schema b empty).1]
  exact ⟨rfl,rfl⟩

include mono in
theorem fact (m : (sym,v) ∈ out.facts) :
    ∃ n src, Facts p out (hostOnly closed es archive) sym n src v := by
  obtain ⟨n,q,src,eq,raw,leaf⟩ := resolve h plain (h.worker_request.mp (h.fact.mp m).1)
  obtain ⟨_,_,b⟩ := h.layout.sources
  have empty := reused h plain
  have live : n ∈ l.workers.reads := h.units.sources ▸ src.1
  have flag bit : Environment.Requires l.workers.graph sym bit ↔ Feature p n bit := by
    rw [←eq,feature b empty mono live]
  have emitted := (h.fact.mp m).2
  refine ⟨n,q,src,fun bit => (h.features m).trans (flag bit),?_,?_⟩
  · intro available
    obtain ⟨_,_,lookup⟩ := h.layout.facts
    rw [←emitted,(lookup sym).installed (leaf.symm ▸ available)]
    exact raw
  intro unit
  obtain ⟨abi,body,key,required,_,fp,clobbersFP,par,banks⟩ := h.grants m (leaf.trans unit)
  have all (sep : SeparateCleanup p) k : k ∈ abi.grants ↔ Requires p [n] k := by
    rw [required,←eq,grant b empty mono live sep]
  have min (sep : SeparateCleanup p) trust saved : (∃ w, Workers.prepare p [n] trust saved = .ok w) ↔ abi.grants ⊆ trust := by
    have subset : [n] ⊆ l.workers.reads := by simpa using live
    rw [prepare_iff h.layout.prepared empty subset]
    simp only [←all sep]; rfl
  have banked : abi.banks ↔ Banked p out (hostOnly closed es archive) n sym := by
    rw [banks,h.layout.banked,←h.units.banks,flag]
    rfl
  have ordered : Grants.Ordered abi.grants := by
    have made : (l.facts.read sym).body = Body.pack (opaqueBody l.workers.byName[sym]! abi) := emitted ▸ body
    have selected_ : (l.facts.read sym).body.decl.nativeLeaf = some (.linked ⟨abi,_⟩) := congrArg (fun q : Body => q.decl.nativeLeaf) made
    exact h.layout.ordered (leaf.trans unit) selected_
  rw [body]
  exact ⟨_,rfl,key,fp.trans (flag _),clobbersFP.trans (flag _),par.trans (flag _),banked,ordered,all,min⟩

include mono in
theorem internal {r : Recipe} (mem : r ∈ out.units) (worker : r.host = false) :
    ∃ n src, Binding p out r.symbol n src ∧ (r.runtime ↔ Runtime p out (hostOnly closed es archive) n r.symbol) := by
  obtain ⟨in_,_,_,_,recipe⟩ := h.units.internal mem worker
  obtain ⟨n,q,src,eq,_⟩ := resolve h plain in_
  obtain ⟨_,_,b⟩ := h.layout.sources
  have empty := reused h plain
  have live : n ∈ l.workers.reads := h.units.sources ▸ src.1
  have feature_ bit : Environment.Requires l.workers.graph r.symbol bit ↔ Feature p n bit := by
    rw [←eq,feature b empty mono live]
  refine ⟨n,q,src,?_⟩
  rw [recipe.runtime,h.runtime]
  simp only [Plans.Runtime,Runtime,Banked,feature_]

omit h plain in
/-- For unnumbered links, source searches recover the individual imports and
    feature masks. The grant equivalence uses separate cleanup names. -/
theorem delivered {req : LinkRequest} (base : Resolution.Grounded inputs units)
    (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    let standalone := hostOnly req.closed req.exports (.ofList req.archiveWorkers)
    ∃ p, link units = .ok p ∧
      (∀ sym v, (sym,v) ∈ out.facts → ∃ n q, Facts p out standalone sym n q v) ∧
      ∀ r ∈ out.units, r.host = false → ∃ n q, Binding p out r.symbol n q ∧ (r.runtime ↔ Runtime p out standalone n r.symbol) := by
  obtain ⟨p,_,_,_,linked,cert⟩ := Plans.compiled ran
  have normal := base.concrete linked
  exact ⟨p,linked,fun _ _ => fact cert plain normal,fun _ => internal cert plain normal⟩

end ViveProofs.Packages.Reselection
