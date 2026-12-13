-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Interpretation
import Vive.Core.Typing.Projection

namespace Vive.Compiler.Correspondence.Selection
open Core Reference Reference.Machine

/-- Validate a concrete entry with a local body. -/
structure Validation (src : Inputs) (linked graph : Checked) (named : Names) (root : String)
    extends Interpretation src linked graph named root where
  instance_ : instanceOf named root = some ⟨root,[]⟩
  local_ : (graph.findProc? root).any (·.decl.nativeLeaf.isNone)

abbrev Validation.context (cert : Validation src linked graph named root) : Context :=
  cert.toInterpretation.context

def validate (src : Inputs) (linked graph : Checked) (named : Names) (root : String) :
    Result (Validation src linked graph named root) := do
  if entry : (instanceOf named root == some ⟨root,[]⟩) = true ∧ (graph.findProc? root).any (·.decl.nativeLeaf.isNone) then
    return ⟨← interpret src linked graph named root root,eq_of_beq entry.1,entry.2⟩
  else throw "selection requires the original concrete entry with a body"

theorem validate_names (done : validate src linked graph named root = .ok cert) :
    cert.forward.names = cert.meaning.procs.map (·.decl.name) ∧
      cert.backward.names = graph.procs.map (·.decl.name) := by
  unfold validate at done
  split at done <;> try contradiction
  obtain ⟨_,found,done⟩ := Result.bind_ok done
  cases done
  simpa using interpret_names found

namespace Validation
variable (cert : Validation src linked graph named root)

theorem origin (hit : cert.meaning.findProc? n = some a) :
    a.decl.name = n ∧ Origin cert.context a := cert.toInterpretation.origin hit

theorem definition (inside : n ∈ cert.forward.names) (selected : instanceOf named n = some i) :
    ∃ raw a b, Original cert.context i raw a ∧ cert.meaning.findProc? n = some a ∧
      graph.findProc? n = some b ∧ Alignment.Body cert.meaning graph cert.forward.names a b :=
  cert.toInterpretation.definition inside selected

theorem package (cert : Validation (packages units) linked graph named root)
    (inside : n ∈ cert.forward.names) (selected : instanceOf named n = some i) :
    ∃ raw a b, MemberSource units i.name raw ∧ Original cert.context i raw a ∧
      cert.meaning.findProc? n = some a ∧ graph.findProc? n = some b ∧
      Alignment.Body cert.meaning graph cert.forward.names a b := by
  obtain ⟨raw,a,b,original,rest⟩ := cert.definition inside selected
  exact ⟨raw,a,b,read_member original.read,original,rest⟩

theorem entry :
    ∃ raw a b, src.definition root = some raw ∧ Original cert.context ⟨root,[]⟩ raw a ∧
      cert.meaning.findProc? root = some a ∧ graph.findProc? root = some b ∧
      Alignment.Site cert.meaning graph cert.forward.names a b 0 0 := by
  obtain ⟨raw,a,b,o,ha,hb,pair⟩ := cert.definition cert.forward.rootMem cert.instance_
  have local_ : b.decl.nativeLeaf = none := by
    have check := cert.local_
    rw [hb] at check
    simpa using check
  have lhs : a.decl.nativeLeaf = none := pair.header.2.1.trans local_
  have actual : raw.decl.nativeLeaf = none := by
    obtain ⟨_,_,layout,_⟩ := o.assembled
    rw [layout] at lhs
    exact lhs
  have read : src.read root = some raw := o.read
  have body : src.definition root = some raw := by
    cases h : src.definition root <;> simp [Inputs.read,h] at read
    · obtain ⟨_,_,rfl⟩ := read
      cases actual
    · rw [read]
  exact ⟨raw,a,b,body,o,ha,hb,pair.enter lhs⟩

/-- Both directions preserve the same provider, including its state and
    any recorded trace. No external implementation is proved by this claim. -/
theorem run (before : cert.meaning.findProc? root = some a) (after : graph.findProc? root = some b) :
    (∃ r, Provider.Execution cert.meaning policy oracle (frame a args) [] m start r final host ∧
      Link.outcome r = out) ↔
    (∃ r, Provider.Execution graph policy oracle (frame b args) [] m start r final host ∧
      Link.outcome r = out) := by
  obtain ⟨_,_,_,_,_,h,h',site⟩ := cert.entry
  cases Option.some.inj (h.symm.trans before)
  cases Option.some.inj (h'.symm.trans after)
  constructor
  · rintro ⟨_,e,same⟩
    obtain ⟨r,other,eq⟩ := cert.forward.run before after site.local_ e
    exact ⟨r,other,eq.symm.trans same⟩
  · rintro ⟨_,e,same⟩
    obtain ⟨r,other,eq⟩ := cert.backward.run after before (site.body.header.2.1.symm.trans site.local_) e
    exact ⟨r,other,eq.symm.trans same⟩

theorem reference (before : cert.meaning.findProc? root = some a) (after : graph.findProc? root = some b) :
    (∃ n r, exec cert.meaning policy n (frame a args) [] m = .ok (r,final) ∧ Link.outcome r = out) ↔
    (∃ n r, exec graph policy n (frame b args) [] m = .ok (r,final) ∧ Link.outcome r = out) := by
  have equiv := cert.run (policy := policy) (oracle := Provider.closed) (start := ()) (host := ())
    (args := args) (m := m) (final := final) (out := out) before after
  constructor <;> rintro ⟨_,_,ran,h⟩
  · obtain ⟨_,e,same⟩ := equiv.mp ⟨_,.of_exec ran,h⟩
    obtain ⟨_,n,ok⟩ := e.closed
    exact ⟨n,_,ok,same⟩
  · obtain ⟨_,e,same⟩ := equiv.mpr ⟨_,.of_exec ran,h⟩
    obtain ⟨_,n,ok⟩ := e.closed
    exact ⟨n,_,ok,same⟩

/-- A direct copy specialized to a word uses the same value and destination. -/
theorem wordCopy (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.scalar d (.copy s)) y z))
    (formal : (Check.slotAt raw.decl s).ty ≠ .word)
    (actual : (Check.slotAt raw.decl s).ty.subst (raw.decl.params.zip i.types) = .word)
    (present : liveAt slots s = .ok (.word value)) :
    ∃ l r, b.code[Alignment.head b j]? = some (.step (.set d (.reg s)) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      runOp policy slots m (.set d (.reg s)) = runOp policy slots m (.scalar d (.copy s)) := by
  obtain ⟨act,picked,sequence⟩ := o.instruction hit site.live
  simp [Context.expansion,context,action,plan,instruction,formal,actual] at picked
  subst act
  obtain ⟨l,r,h,yes,_⟩ := site.step sequence
  refine ⟨l,r,h,yes,?_⟩
  simp [runOp,scalarResult,readArg,present,bind,Except.bind,pure,Except.pure]

/-- Generic windows resolve the parent and child types together. This
    establishes both their strides and which side supplies the layout. -/
theorem view (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.object (.view d s x n placeholder)) y z))
    (generic : (raw.decl.params.zip i.types).isEmpty = false) :
    ∃ opening l r, ObjectShape.opening src.records
        ((Check.slotAt raw.decl s).ty.subst (raw.decl.params.zip i.types))
        ((Check.slotAt raw.decl d).ty.subst (raw.decl.params.zip i.types)) = .ok opening ∧
      b.code[Alignment.head b j]? = some (.step (.object (.view d s x n opening)) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      Alignment.Site cert.meaning graph cert.forward.names a b z r := by
  obtain ⟨act,picked,sequence⟩ := o.instruction hit site.live
  simp only [Context.expansion,context,action,plan,instruction] at picked
  cases layout : ObjectShape.opening src.records
      ((Check.slotAt raw.decl s).ty.subst (raw.decl.params.zip i.types))
      ((Check.slotAt raw.decl d).ty.subst (raw.decl.params.zip i.types)) <;>
    simp [specializedObject,generic,layout,Except.toOption] at picked
  rename_i opening
  subst act
  obtain ⟨l,r,h,yes,no⟩ := site.step sequence
  exact ⟨opening,l,r,rfl,h,yes,no rfl⟩

/-- Specialization resolves the same nominal path against both substituted types. -/
theorem project (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.object (.project d s x placeholder)) y z))
    (parent : (Check.slotAt raw.decl s).ty = .view parentEdit outer)
    (child : (Check.slotAt raw.decl d).ty = .view childEdit elem) :
    ∃ pr l r, ObjectShape.projection src.records (outer.subst (raw.decl.params.zip i.types))
        (elem.subst (raw.decl.params.zip i.types)) placeholder.path = .ok pr ∧
      pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size ∧
      b.code[Alignment.head b j]? = some (.step (.object (.project d s x pr)) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      Alignment.Site cert.meaning graph cert.forward.names a b z r := by
  obtain ⟨act,picked,sequence⟩ := o.instruction hit site.live
  simp only [Context.expansion,context,action,plan,instruction] at picked
  cases made : ObjectShape.projection src.records (outer.subst (raw.decl.params.zip i.types))
      (elem.subst (raw.decl.params.zip i.types)) placeholder.path <;>
    simp [specializedObject,parent,child,made,Except.toOption] at picked
  rename_i pr
  subst act
  obtain ⟨l,r,h,yes,no⟩ := site.step sequence
  exact ⟨pr,l,r,rfl,ObjectShape.projection_within made,h,yes,no rfl⟩

theorem call (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.call n ts args ws) y z)) :
    let request := ProcInstance.ofCall n ts (raw.decl.params.zip i.types)
    ∃ chosen symbol l r projected, choose src.bindings request = some chosen ∧
      linked.selectMethod request = .ok chosen ∧ instanceOf named symbol = some chosen ∧
      symbol ∈ cert.forward.names ∧ specializedWindows src raw.decl (raw.decl.params.zip i.types) args ws = some projected ∧
      b.code[Alignment.head b j]? = some (.step (.call symbol [] args projected) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      (Alignment.refusal cert.meaning graph (.call symbol [] args projected) →
        Alignment.Site cert.meaning graph cert.forward.names a b z r) := by
  obtain ⟨act,picked,sequence⟩ := o.instruction hit site.live
  cases sized : specializedWindows src raw.decl (raw.decl.params.zip i.types) args ws <;>
    simp [Context.expansion,context,action,plan,instruction,sized] at picked
  cases selection : target src linked named (.ofCall n ts (raw.decl.params.zip i.types)) <;> simp [selection] at picked
  rename_i symbol
  subst act
  obtain ⟨impl,chosen,checked,_,roundtrip⟩ := target_selected selection
  obtain ⟨l,r,edges⟩ := site.step sequence
  exact ⟨impl,symbol,l,r,_,chosen,checked,roundtrip,site.calls sequence,rfl,edges⟩

theorem callback (o : Original cert.context i raw a)
    (same : Alignment.Body cert.meaning graph cert.forward.names a b)
    (hit : raw.decl.callback = some (n,ts)) :
    let request := ProcInstance.ofCall n ts (raw.decl.params.zip i.types)
    ∃ chosen symbol, choose src.bindings request = some chosen ∧ linked.selectMethod request = .ok chosen ∧
      instanceOf named symbol = some chosen ∧ symbol ∈ cert.forward.names ∧ b.decl.callback = some (symbol,[]) := by
  have callback := o.callback
  simp only [Context.callback,context,hit,Option.mapM] at callback
  cases selection : target src linked named (.ofCall n ts (raw.decl.params.zip i.types)) <;>
    simp [selection] at callback
  rename_i symbol
  obtain ⟨impl,chosen,checked,_,roundtrip⟩ := target_selected selection
  exact ⟨impl,symbol,chosen,checked,roundtrip,same.header.2.2.2.1 (symbol,[]) callback.symm,
    by rw [same.header.2.2.1.2.2,←callback]; rfl⟩

/-- The ordered initialization leading to a specialized operation.
    Administrative jumps do not count as assignments. -/
inductive Prelude (b : CheckedProc) : Nat → List Op → Nat → Prop
  | nil : Prelude b j [] (Alignment.head b j)
  | next (write : b.code[Alignment.head b j]? = some (.step op y z))
      (rest : Prelude b y ops last) : Prelude b j (op::ops) last

private theorem sequence (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (writes : Sequence a.code pc (.step (.call symbol [] args []) y z) pre) :
    ∃ last l r, Prelude b j pre last ∧ symbol ∈ cert.forward.names ∧
      b.code[last]? = some (.step (.call symbol [] args []) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      (Alignment.refusal cert.meaning graph (.call symbol [] args []) →
        Alignment.Site cert.meaning graph cert.forward.names a b z r) := by
  induction pre generalizing pc j with
  | nil =>
    obtain ⟨l,r,edges⟩ := site.step writes
    exact ⟨_,l,r,.nil,site.calls writes,edges⟩
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := writes.cons
    obtain ⟨_,_,write,yes,_⟩ := site.step first
    obtain ⟨_,l,r,path,tail⟩ := ih yes rest
    exact ⟨_,l,r,.next write path,tail⟩

theorem derived (inside : n ∈ cert.forward.names) (library : cert.keys.library.findProc? n = some q) :
    instanceOf named n = none ∧ cert.meaning.findProc? n = some q ∧
    ∃ defs b, Keys.generate src.records cert.keys.requests cert.keys.name
        (KeyLower.helperSymbol cert.keys.entry) = .ok defs ∧
      Core.check {records := src.records, procs := defs} = .ok cert.keys.library ∧
      graph.findProc? n = some b ∧ Alignment.Body cert.meaning graph cert.forward.names q b := by
  obtain ⟨a,b,before,after,pair⟩ := cert.forward.lookup n inside
  obtain ⟨name,h⟩ := cert.origin before
  rcases h with ⟨_,_,o⟩|⟨generated,read⟩
  · have authored := o.authored
    simp only [context,name,library] at authored
    cases authored
  · rw [name] at read generated
    cases Option.some.inj (read.symm.trans library)
    obtain ⟨defs,source,checked⟩ := recipes_checked cert.generated library
    exact ⟨generated,before,defs,b,source,checked,after,pair⟩

/-- Includes owned, borrowed, and aliasing operands. The worker executed
    by the compiled call belongs to the independently rechecked key library. -/
theorem key (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some ins)
    (request : plan i raw pc ins = .worker kind ty pre args y z) :
    let symbol := cert.keys.name kind ty
    (kind,ty) ∈ cert.keys.requests ∧ ∃ last l r w,
      Prelude b j pre last ∧ b.code[last]? = some (.step (.call symbol [] args []) l r) ∧
      symbol ∈ cert.forward.names ∧ cert.keys.library.findProc? symbol = some w ∧
      cert.meaning.findProc? symbol = some w ∧ instanceOf named symbol = none ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      (Alignment.refusal cert.meaning graph (.call symbol [] args []) →
        Alignment.Site cert.meaning graph cert.forward.names a b z r) := by
  obtain ⟨_,picked,seq⟩ := o.instruction hit site.live
  simp only [Context.expansion,context,action,request] at picked
  obtain ⟨typed,present,rfl⟩ := Recipe.invoked picked
  obtain ⟨w,library⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨last,l,r,path,inside,op,edges⟩ := cert.sequence site seq
  obtain ⟨fresh,worker,_⟩ := cert.derived inside library
  exact ⟨typed,last,l,r,w,path,op,inside,library,worker,fresh,edges⟩

/-- With no admitted body, the linked worker has exactly the provider
    identity, restrictions and refusal policy published by this member. -/
theorem opaqueBinding (cert : Validation (packages units) linked graph named root)
    (inside : n ∈ cert.forward.names) (selected : instanceOf named n = some i)
    (absent : (packages units).definition i.name = none) :
    ∃ u ∈ units, ∃ m ∈ u.members, ∃ b,
      m.signature.name = i.name ∧ m.body = none ∧ graph.findProc? n = some b ∧
      b.decl.nativeLeaf = some (.linked ⟨m.abi,m.withoutRefusal⟩) ∧
      Link.cABI b.decl = Link.cABI m.signature ∧ b.decl.providerEffect = m.signature.providerEffect := by
  obtain ⟨raw,a,b,o,_,hit,pair⟩ := cert.definition inside selected
  have h := o.read
  simp [context,Inputs.read,absent] at h
  obtain ⟨m,picked,body⟩ := h
  obtain ⟨u,owner,member,name,empty⟩ := external_member picked
  have leaf := pair.header.2.1
  have mode := pair.header.2.2.1.1
  have effect := pair.header.2.2.1.2.1.1
  obtain ⟨_,_,layout,_⟩ := o.assembled
  rw [layout,←body] at leaf mode effect
  exact ⟨u,owner,m,member,b,name,empty,hit,leaf.symm,mode.symm,effect.symm⟩

/-- Starting at an admitted key operation, follow the concrete prelude to
    the real worker. Its independent recipe fixes projection and call order. -/
theorem traversal (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some ins) (request : plan i raw pc ins = .worker kind ty pre args y z)
    (recipe : Traversal.describe src.records kind ty = some script) :
    let symbol := cert.keys.name kind ty
    ∃ last l r q, Prelude b j pre last ∧ b.code[last]? = some (.step (.call symbol [] args []) l r) ∧
      graph.findProc? symbol = some q ∧ Traversal.Matches graph cert.keys q script 0 := by
  obtain ⟨used,last,l,r,_,path,call_,inside,_⟩ := cert.key o site hit request
  obtain ⟨_,q,_,found,_⟩ := cert.forward.lookup _ inside
  exact ⟨last,l,r,q,path,call_,found,cert.traversals _ used q script found recipe⟩

/-- The same interpretation applies recursively to an observed field
    operation, with the accumulated memory and exact argument order. -/
theorem observedKey (used : (kind,ty) ∈ cert.keys.requests)
    (recipe : Traversal.describe src.records kind ty = some script)
    (ran : Traversal.Observed graph policy (.call (cert.keys.name kind ty) [] xs []) s m ok t after) :
    ∃ q values, graph.findProc? (cert.keys.name kind ty) = some q ∧
      Traversal.Evaluates graph cert.keys policy script (entrySlots q (gatherArgs s xs)) m ok values after ∧
      t = restoreArgs (moveArgs s xs) xs values := by
  cases ran with
  | op bad => cases bad
  | call target _ body =>
    unfold Machine.findProc at target
    split at target <;> cases target
    rename_i hit
    exact ⟨_,_,hit,(cert.traversals _ used _ _ hit recipe).result body,rfl⟩

end Validation
end Vive.Compiler.Correspondence.Selection
