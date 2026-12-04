-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Origins
import Vive.Compiler.Correspondence.Traversal
import Vive.Core.Typing.Projection

namespace Vive.Compiler.Correspondence.Selection
open Core Reference Reference.Machine

/-- Rechecking can reorder nominal declarations. The named layouts,
    field order, grants, and ownership policies must survive. -/
abbrev Records (source placed : List Record) :=
  (∀ r ∈ source, placed.find? (·.name == r.name) = some r) ∧
  (∀ r ∈ placed, source.find? (·.name == r.name) = some r)

theorem Records.same (h : Records source placed) (n : String) :
    source.find? (·.name == n) = placed.find? (·.name == n) := by
  cases s : source.find? (·.name == n) with
  | some r =>
    have found := h.1 r (List.mem_of_find?_eq_some s)
    have name : r.name = n := by simpa using List.find?_some s
    simpa only [name] using found.symm
  | none =>
    cases p : placed.find? (·.name == n) with
    | none => rfl
    | some r =>
      have found := h.2 r (List.mem_of_find?_eq_some p)
      have name : r.name = n := by simpa using List.find?_some p
      simp [name,s] at found

/-- The source meaning uses instantiated package members and the isolated
    structural key library. Worker names and byte addresses are proposals. -/
structure Validation (src : Inputs) (linked graph : Checked) (named : Names) (root : String) where
  keys : Recipe
  generated : recipes src.records keys.entry keys.requests = .ok keys.library
  traversals : ∀ key ∈ keys.requests, Traversal.CheckedKey src.records graph keys key
  meaning : Checked
  records : Records src.records linked.records ∧ Records src.records graph.records
  instance_ : instanceOf named root = some ⟨root,[]⟩
  local_ : (graph.findProc? root).any (·.decl.nativeLeaf.isNone)
  origins : ∀ a ∈ meaning.procs, Origin ⟨src,linked,named,graph.byteData,keys⟩ a
  forward : Alignment.Certificate meaning graph root
  backward : Alignment.Certificate graph meaning root

abbrev Validation.context (cert : Validation src linked graph named root) : Context :=
  ⟨src,linked,named,graph.byteData,cert.keys⟩

def validate (src : Inputs) (linked graph : Checked) (named : Names) (root : String) :
    Result (Validation src linked graph named root) := do
  if entry : (instanceOf named root == some ⟨root,[]⟩) = true ∧ (graph.findProc? root).any (·.decl.nativeLeaf.isNone) then
    if records : Records src.records linked.records ∧ Records src.records graph.records then
      let requests ← KeyLower.requests linked (named.map Prod.fst)
      match generated : recipes src.records root requests with
      | .error e => throw e
      | .ok library =>
        let keys := Recipe.mk root requests library
        let valid ← Traversal.check src.records graph keys requests
        let context := Context.mk src linked named graph.byteData keys
        let workers ← graph.procs.mapM fun q => context.worker q.decl.name
        let meaning : Checked := {records := src.records,procs := workers.map Subtype.val,byteData := graph.byteData}
        have origins : ∀ a ∈ meaning.procs, Origin context a := by
          intro a h
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
          exact b.property
        return ⟨keys,generated,valid.down,meaning,records,eq_of_beq entry.1,entry.2,origins,
          ← Alignment.certify meaning graph root, ← Alignment.certify graph meaning root⟩
    else throw "linked record layouts differ from the admitted declarations"
  else throw "selection requires the original concrete entry with a body"

namespace Validation
variable (cert : Validation src linked graph named root)

theorem origin (hit : cert.meaning.findProc? n = some a) :
    a.decl.name = n ∧ Origin cert.context a := by
  rw [Checked.findProc?_eq] at hit
  exact ⟨by simpa using List.find?_some hit,cert.origins a (List.mem_of_find?_eq_some hit)⟩

theorem definition (inside : n ∈ cert.forward.names) (selected : instanceOf named n = some i) :
    ∃ raw a b, Original cert.context i raw a ∧ cert.meaning.findProc? n = some a ∧
      graph.findProc? n = some b ∧ Alignment.Body cert.meaning graph cert.forward.names a b := by
  obtain ⟨a,b,ha,hb,same⟩ := cert.forward.lookup n inside
  obtain ⟨name,h⟩ := cert.origin ha
  rcases h with ⟨j,raw,read⟩|⟨none,_⟩
  · have hi : instanceOf named n = some j := name ▸ read.selected
    cases Option.some.inj (hi.symm.trans selected)
    exact ⟨raw,a,b,read,ha,hb,same⟩
  · exact False.elim (by simp [name,context,selected] at none)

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
    rw [o.frame] at lhs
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

/-- Object windows use the substituted element's layout from the admitted
    records. Both outcome edges correspond at the selected site. -/
theorem view (o : Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.object (.view d s x n placeholder)) y z))
    (formal : (Check.slotAt raw.decl d).ty = .view edit elem)
    (changed : elem.subst (raw.decl.params.zip i.types) ≠ elem) :
    ∃ shape l r, ObjectShape.ofType src.records (elem.subst (raw.decl.params.zip i.types)) = .ok shape ∧
      b.code[Alignment.head b j]? = some (.step (.object (.view d s x n {placeholder with layout := shape.layout})) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      Alignment.Site cert.meaning graph cert.forward.names a b z r := by
  obtain ⟨act,picked,sequence⟩ := o.instruction hit site.live
  simp only [Context.expansion,context,action,plan,instruction] at picked
  cases layout : ObjectShape.ofType src.records (elem.subst (raw.decl.params.zip i.types)) <;>
    simp [specializedObject,formal,changed,layout,Except.toOption] at picked
  rename_i shape
  subst act
  obtain ⟨l,r,h,yes,no⟩ := site.step sequence
  exact ⟨shape,l,r,rfl,h,yes,no rfl⟩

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
    ∃ chosen symbol l r, choose src.bindings request = some chosen ∧
      linked.selectMethod request = .ok chosen ∧ instanceOf named symbol = some chosen ∧
      symbol ∈ cert.forward.names ∧ b.code[Alignment.head b j]? = some (.step (.call symbol [] args ws) l r) ∧
      Alignment.Site cert.meaning graph cert.forward.names a b y l ∧
      (Alignment.refusal cert.meaning graph (.call symbol [] args ws) →
        Alignment.Site cert.meaning graph cert.forward.names a b z r) := by
  obtain ⟨act,picked,sequence⟩ := o.instruction hit site.live
  cases selection : target src linked named (.ofCall n ts (raw.decl.params.zip i.types)) <;>
    simp [Context.expansion,context,action,plan,instruction,selection] at picked
  rename_i symbol
  subst act
  obtain ⟨impl,chosen,checked,_,roundtrip⟩ := target_selected selection
  obtain ⟨l,r,edges⟩ := site.step sequence
  exact ⟨impl,symbol,l,r,chosen,checked,roundtrip,site.calls sequence,edges⟩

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
      b.decl.foreignMode = m.signature.foreignMode ∧ b.decl.providerEffect = m.signature.providerEffect := by
  obtain ⟨raw,a,b,o,_,hit,pair⟩ := cert.definition inside selected
  have h := o.read
  simp [context,Inputs.read,absent] at h
  obtain ⟨m,picked,body⟩ := h
  obtain ⟨u,owner,member,name,empty⟩ := external_member picked
  have leaf := pair.header.2.1
  have mode := pair.header.2.2.1.1
  have effect := pair.header.2.2.1.2.1.1
  rw [o.frame,←body] at leaf mode effect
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
      Traversal.Evaluates graph cert.keys policy script (entrySlots q (CallSlots.gather s xs)) m ok values after ∧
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
