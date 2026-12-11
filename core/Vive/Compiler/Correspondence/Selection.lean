-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link
import Vive.Compiler.Package.Admission
import Vive.Core.KeyLower
import Vive.Core.SSA.Physical
import Vive.Core.TypeLayout

/-! Interpret calls from the admitted definitions and policy rows. The
    comparison never takes a body or an implementation choice from the
    linked output. Only its list of concrete worker names is a proposal. -/
namespace Vive.Compiler.Correspondence.Selection
open Core Reference

abbrev Names := List (ProcInstance × String)

def instanceOf (named : Names) (symbol : String) : Option ProcInstance :=
  if named.isEmpty then some ⟨symbol,[]⟩
  else (named.find? (·.2 == symbol)).map Prod.fst

def symbolOf (named : Names) (i : ProcInstance) : Option String :=
  if named.isEmpty then if i.types.isEmpty then some i.name else none
  else named.lookup i

structure Inputs where
  definition : String → Option Package.Body
  bindings : MethodTable
  records : List Record
  external : String → Option Package.Member := fun _ => none

def standalone (input : Checked) : Inputs :=
  {definition := fun n => (input.findProc? n).map Package.Body.pack,
   bindings := input.methods, records := input.records}

/-- The admitted member and body must describe the same call, including
    each formal's entry/exit occupancy and exact or alternative parents. -/
abbrev SameContract (signature body : Proc) :=
  signature.name = body.name ∧ signature.params = body.params ∧
  signature.args.length = body.args.length ∧
  (Link.places signature).take signature.args.length = (Link.places body).take body.args.length ∧
  signature.requiredReadOnly = body.requiredReadOnly ∧ signature.capabilities = body.capabilities ∧
  signature.nativeLeaf = body.nativeLeaf ∧ Link.SameBoundary id signature body

private def definition (m : Package.Member) (name : String) : Option Package.Body := do
  let body ← m.body
  if m.signature.name = name ∧ SameContract m.signature body.decl then some body else none

/-- Inspect the original archive members, before coalescing or rechecking a
    specialized worker. An opaque signature is never evidence for a body. -/
def packages (units : List Package.Unit) : Inputs :=
  let body := fun name => units.findSome? fun u => u.members.findSome? (definition · name)
  let external := fun name => units.findSome? fun u =>
    u.members.find? (fun m => m.signature.name == name && m.body.isNone)
  ⟨body,units.flatMap (·.methods),(units.flatMap (·.records)).eraseDups,external⟩

theorem package_member (read : (packages units).definition name = some raw) :
    ∃ u ∈ units, ∃ m ∈ u.members, m.signature.name = name ∧
      m.body = some raw ∧ SameContract m.signature raw.decl := by
  obtain ⟨u,included,member⟩ := List.exists_of_findSome?_eq_some read
  obtain ⟨m,owner,h⟩ := List.exists_of_findSome?_eq_some member
  cases body : m.body <;> simp only [definition,body,bind,Option.bind,reduceCtorEq] at h
  split at h
  · rename_i agrees
    cases h
    exact ⟨u,included,m,owner,agrees.1,body,agrees.2⟩
  · contradiction

/-- Apply priority across all contributing units. In particular an exact
    binding from a dependency wins over a local default. -/
def choose (rows : MethodTable) (requested : ProcInstance) : Option ProcInstance :=
  let bs := rows.filterMap fun (n,row) => if n == requested.name then some row else none
  if bs.isEmpty then some requested else
  let exact := bs.findSome? fun b => b.targets.lookup requested.types
  let receiver := bs.findSome? fun b => b.receiverTarget? requested.types
  let family := bs.findSome? fun b => b.familyTarget? requested.types
  exact.map (fun n => ⟨n,[]⟩) <|> receiver.map (fun n => ⟨n,requested.types.tail⟩) <|>
    (if bs.any (·.hasDefault) then some requested else family.map fun (n,ts) => ⟨n,ts⟩)

def target (src : Inputs) (linked : Checked) (named : Names) (requested : ProcInstance) : Option String := do
  let choice ← choose src.bindings requested
  let actual ← (linked.selectMethod requested).toOption
  guard (actual == choice)
  let sym ← symbolOf named choice
  guard (instanceOf named sym == some choice)
  return sym

theorem target_selected (h : target src linked named request = some symbol) :
    ∃ i, choose src.bindings request = some i ∧ linked.selectMethod request = .ok i ∧
      symbolOf named i = some symbol ∧ instanceOf named symbol = some i := by
  unfold target at h
  cases request_ : choose src.bindings request <;> simp [request_,bind,Option.bind] at h
  rename_i choice
  cases checked : linked.selectMethod request <;> simp [checked,Except.toOption] at h
  rename_i actual
  by_cases same : actual = choice
  · subst actual
    cases assigned : symbolOf named choice <;> simp [guard,assigned,Option.bind] at h
    rename_i dest
    by_cases roundtrip : instanceOf named dest = some choice
    · simp [guard,roundtrip,Option.bind] at h
      subst dest
      exact ⟨choice,rfl,rfl,assigned,roundtrip⟩
    · simp [guard,roundtrip,Option.bind] at h
  · simp [guard,same,Option.bind] at h

/-- Reconstruct the geometry of a typed view from the admitted element
    and nominal record definitions. Only substitution can change it. -/
def specializedObject (src : Inputs) (d : Proc) (args : List (String × Ty))
    (op : ObjectOp Nat Arg) : Option (ObjectOp Nat Arg) := do
  if let .view dst parent pos count _ := op then
    if args.isEmpty then return op
    let opening ← (ObjectShape.opening src.records
      ((Check.slotAt d parent).ty.subst args) ((Check.slotAt d dst).ty.subst args)).toOption
    return .view dst parent pos count opening
  if let .project dst parent index pr := op then
    let .view _ outer := (Check.slotAt d parent).ty | none
    let geometry ← match (Check.slotAt d dst).ty with
      | .view _ elem => (ObjectShape.projection src.records (outer.subst args) (elem.subst args) pr.path).toOption
      | .bytes | .mutbytes => (ObjectShape.selectWindow src.records (outer.subst args) none pr.path).toOption
      | _ => none
    return .project dst parent index geometry
  let place ← match op with
    | .read _ v .. | .write v .. => pure v
    | _ => return op
  let .view _ elem := (Check.slotAt d place).ty | none
  let ty := elem.subst args
  if ty == elem then return op
  let shape ← (ObjectShape.ofType src.records ty).toOption
  match op with
  | .read dst v i _ => return .read dst v i shape
  | .write v i s _ => return .write v i s shape
  | _ => return op

/-- View strides and explicit layout queries have become word assignments.
    Match their source operands and the original literal before substituting. -/
def specializedLiteral (src : Inputs) (d : Proc) (args : List (String × Ty))
    (pc dst : Nat) (old : UInt64) : Option UInt64 := do
  if args.isEmpty then return old
  let some line := d.body[pc]? | return old
  match line.words with
  | "read.place" :: out :: view :: "stride" :: edge =>
    guard (Check.Continuation.parse edge).isOk
    let scope := Check.OperandScope.ofProc d
    guard ((← (scope.typed out .word).toOption) == dst)
    let ty := (scope.slot (← (scope.index view).toOption)).ty
    let .view _ elem := ty | do
      guard ((Check.viewStride? src.records ty).bind Except.toOption == some old.toNat)
      return old
    let formal ← (ObjectShape.layoutOf src.records elem).toOption
    guard (formal.size == old.toNat)
    let actual ← (ObjectShape.layoutOf src.records (elem.subst args)).toOption
    let size := actual.size
    guard (size < UInt64.size)
    return size.toUInt64
  | op :: out :: spelling :: edge =>
    let some query := Source.LayoutQuery.fromOp? op | return old
    let some [t] := line.resolvedCall | none
    guard (TypeExpr.read spelling).isOk
    guard (Check.Continuation.parse edge).isOk
    let scope := Check.OperandScope.ofProc d
    guard ((← (scope.typed out .word).toOption) == dst)
    guard ((← (TypeLayout.measure src.records t query).toOption) == old)
    (TypeLayout.measure src.records (t.subst args) query).toOption
  | _ => return old

theorem specializedLiteral_changed (made : specializedLiteral src d args pc dst old = some value)
    (changed : old ≠ value) :
    let scope := Check.OperandScope.ofProc d
    ∃ row name edge, d.body[pc]? = some row ∧ (Check.Continuation.parse edge).isOk ∧
      scope.typed name .word = .ok dst ∧
      ((∃ view index w t before after, row.words = "read.place" :: name :: view :: "stride" :: edge ∧
        scope.index view = .ok index ∧ (scope.slot index).ty = .view w t ∧
        ObjectShape.ofType src.records t = .ok before ∧ before.layout.size = old.toNat ∧
        ObjectShape.ofType src.records (t.subst args) = .ok after ∧ after.layout.size = value.toNat) ∨
       (∃ query : Source.LayoutQuery, ∃ spelling t, row.words = query.op :: name :: spelling :: edge ∧
        (TypeExpr.read spelling).isOk ∧ row.resolvedCall = some [t] ∧
        TypeLayout.measure src.records t query = .ok old ∧
        TypeLayout.measure src.records (t.subst args) query = .ok value)) := by
  have ok {α} {r : Result α} {v} : r.toOption = some v → r = .ok v := by
    cases r <;> simp [Except.toOption]
  unfold specializedLiteral at made
  simp only [pure_bind] at made
  split at made
  · exact (changed (Option.some.inj made)).elim
  split at made
  case h_2 => exact (changed (Option.some.inj made)).elim
  rename_i line row
  split at made
  case h_3 => exact (changed (Option.some.inj made)).elim
  · rename_i out view edge words
    simp [guard,Option.bind_eq_some] at made
    obtain ⟨suffix,_,dest,same,index,input,made⟩ := made
    subst dst
    split at made
    case h_2 =>
      simp [guard,Option.bind_eq_some] at made
      exact (changed made.2).elim
    rename_i w t ty
    simp [Option.bind_eq_some] at made
    obtain ⟨_,hb,was,_,ha,fits,result⟩ := made
    obtain ⟨before,source,rfl⟩ := ObjectShape.layoutOf_ok.mp (ok hb)
    obtain ⟨after,target,rfl⟩ := ObjectShape.layoutOf_ok.mp (ok ha)
    refine ⟨line,out,edge,row,suffix,ok dest,
      .inl ⟨view,index,w,t,before,after,words,ok input,ty,source,was,target,?_⟩⟩
    subst value
    exact (UInt64.toNat_ofNat_of_lt fits).symm
  · rename_i op out spell edge _ words
    split at made
    case h_2 => exact (changed (Option.some.inj made)).elim
    rename_i q query
    split at made
    case h_2 => contradiction
    rename_i t typed
    simp [guard,Option.bind_eq_some] at made
    obtain ⟨spelled,suffix,_,dest,same,_,before,was,after⟩ := made
    subst dst
    subst old
    rw [Source.LayoutQuery.fromOp?_iff.mp query] at words
    exact ⟨line,out,edge,row,suffix,ok dest,.inr ⟨q,spell,t,words,spelled,typed,ok before,ok after⟩⟩

/-- A literal changed by specialization had its own SSA identity in the template. -/
theorem specializedLiteral_result
    (made : specializedLiteral src d (d.params.zip types) pc dst old = some value) (changed : old ≠ value) :
    SSA.Builder.literalValue (SSA.Builder.deferredLiteral d) pc dst old = .result pc dst true := by
  have params : d.params.isEmpty = false := by
    cases empty : d.params with
    | nil => simp [specializedLiteral,empty,changed] at made
    | cons => rfl
  obtain ⟨row,_,_,found,_,_,stride | layout⟩ := specializedLiteral_changed made changed
  · obtain ⟨_,_,_,_,_,_,words,_⟩ := stride
    simp [SSA.Builder.literalValue,SSA.Builder.deferredLiteral,params,found,words]
  · obtain ⟨query,_,_,words,_⟩ := layout
    cases query <;> simp [SSA.Builder.literalValue,SSA.Builder.deferredLiteral,params,found,words,Source.LayoutQuery.op]

def instruction (src : Inputs) (linked : Checked) (named : Names)
    (d : Proc) (args : List (String × Ty)) (pc : Nat) : Instr → Option Instr
  | .step (.call n ts xs ws) y z =>
    (target src linked named (.ofCall n ts args)).map fun sym => .step (.call sym [] xs ws) y z
  | ins@(.step (.scalar dst (.copy s)) y z) =>
    let ty := (Check.slotAt d s).ty
    if ty != .word && ty.subst args == .word then some (.step (.set dst (.reg s)) y z)
    else some ins
  | .step (.object op) y z =>
    (specializedObject src d args op).map fun resolved => .step (.object resolved) y z
  | .step (.set dst (.lit value)) y z =>
    (specializedLiteral src d args pc dst value).map fun size => .step (.set dst (.lit size)) y z
  | ins => some ins

def decl (d : Proc) (inst : ProcInstance) (symbol : String) : Proc :=
  let slot := fun (s : Slot) => {s with ty := s.ty.subst (d.params.zip inst.types)}
  { d with name := symbol, params := [], args := d.args.map slot, locals := d.locals.map slot }

/-- Represent already resolved instructions without asking the SSA builder
    to optimize them again. SSA.physical_frame gives the exact allocation. -/
def physical (d : Proc) (code : Array Instr) (cleanup : Cleanup)
    (occupancy : Array Occupancy) : CheckedProc :=
  {decl := d, graph := SSA.physical code, cleanup, occupancy}

def prepare (src : Inputs) (linked : Checked) (named : Names) (symbol : String) : Option CheckedProc := do
  let inst ← instanceOf named symbol
  let d ← src.definition inst.name
  guard (d.decl.name == inst.name && d.decl.params.length == inst.types.length)
  let code ← d.code.mapIdxM (instruction src linked named d.decl (d.decl.params.zip inst.types))
  return physical (decl d.decl inst symbol) code (.explicit d.unwind) (d.occupied.map Occupancy.narrow)

/-- A successful traversal records the resolution at every original PC.
    The identity traversal retains the individual optional results. -/
private theorem mapIdxM_some {f : Nat → α → Option β} {xs : Array α} {ys : Array β}
    (ran : xs.mapIdxM f = some ys) : ys.map some = xs.mapIdx f := by
  have go {rest : List α} {acc : Array β} {out : List β}
      (hit : List.mapIdxM.go f rest acc = some out) :
      out.map some = List.mapIdxM.go (m:=Id) f rest (acc.map some) := by
    induction rest generalizing acc with
    | nil => simpa [List.mapIdxM.go] using congrArg (List.map some) (Option.some.inj hit).symm
    | cons x tail ih =>
      obtain ⟨v,found,next⟩ := Option.bind_eq_some.mp hit
      rw [ih next]
      simp [List.mapIdxM.go,found]
  have list : xs.toList.mapIdxM f = some ys.toList := by rw [←Array.toList_mapIdxM,ran];rfl
  have eq := go (acc:=#[]) list
  apply Array.toList_inj.mp
  have idMap := Array.toList_mapIdxM (xs:=xs) (m:=Id) (f:=f)
  change (xs.mapIdx f).toList = List.mapIdxM.go (m:=Id) f xs.toList #[] at idMap
  rw [idMap]
  simpa using eq

private theorem prepared (h : prepare src linked named symbol = some worker) :
    ∃ i raw, instanceOf named symbol = some i ∧ src.definition i.name = some raw ∧
      worker.decl = decl raw.decl i symbol ∧
      worker.code.map some = raw.code.mapIdx (instruction src linked named raw.decl (raw.decl.params.zip i.types)) := by
  unfold prepare at h
  obtain ⟨i,request,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨raw,body,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨code,mapped,out⟩ := Option.bind_eq_some.mp h
  cases Option.some.inj out
  refine ⟨i,raw,request,body,rfl,?_⟩
  change (SSA.physical code).frame.map some = _
  rw [SSA.physical_frame]
  exact mapIdxM_some mapped

def program (src : Inputs) (linked : Checked) (named : Names) (symbols : List String) : Checked :=
  {records := linked.records, procs := symbols.filterMap (prepare src linked named)}

/-- Execution of the admitted bodies under the independently selected targets
    is compared instruction by instruction, including operands and both exits. -/
structure Certificate (src : Inputs) (linked graph : Checked) (named : Names) (root : String) where
  symbols : List String
  rootName : instanceOf named root = some ⟨root,[]⟩
  link : Link.Certificate (program src linked named symbols) graph id root

def certify (src : Inputs) (linked graph : Checked) (named : Names) (root : String) :
    Result (Certificate src linked graph named root) := do
  let symbols := graph.procs.map (·.decl.name)
  if h : instanceOf named root == some ⟨root,[]⟩ then
    return ⟨symbols,eq_of_beq h,← Link.certify (program src linked named symbols) graph id root⟩
  else throw "the proposed specialization changes the entry instance"

theorem Certificate.run (cert : Certificate src linked graph named root) :
    ∃ a b, (program src linked named cert.symbols).findProc? root = some a ∧
      graph.findProc? root = some b ∧ Link.SameFrame a.decl b.decl ∧
      Link.observation (Machine.exec (program src linked named cert.symbols) policy fuel
        (Machine.frame a args) [] mem) =
      Link.observation (Machine.exec graph policy fuel (Machine.frame b args) [] mem) := by
  obtain ⟨a,b,ha,hb,_⟩ := cert.link.valid.pair cert.link.contains
  exact ⟨a,b,ha,hb,cert.link.run ha hb⟩

private theorem identity : Link.instruction id = id := by
  funext x
  unfold Link.instruction
  split <;> rfl

theorem Certificate.definition (cert : Certificate src linked graph named root)
    (inside : n ∈ cert.link.names) :
    ∃ i raw concrete, instanceOf named n = some i ∧ src.definition i.name = some raw ∧
      graph.findProc? n = some concrete ∧ Link.SameFrame (decl raw.decl i n) concrete.decl ∧
      concrete.code.map some = raw.code.mapIdx (instruction src linked named raw.decl (raw.decl.params.zip i.types)) := by
  obtain ⟨a,b,ha,hb,agrees⟩ := cert.link.valid.pair inside
  rw [Checked.findProc?_eq] at ha
  have key : a.decl.name = n := by simpa using List.find?_some ha
  obtain ⟨symbol,_,built⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some ha)
  obtain ⟨inst,raw,request,body,d,code⟩ := prepared built
  have same : symbol = n := by simpa [d,decl] using key
  subst symbol
  obtain ⟨_,_,_,frame,instructions,_⟩ := agrees
  refine ⟨inst,raw,b,request,body,hb,d ▸ frame,?_⟩
  simpa [instructions,identity] using code

/-- Every input call maps to its selected, bounds-checked instance. The
    concrete call keeps the ordered actuals, windows and two continuations.
    The reverse symbol lookup prevents merging distinct typed targets. -/
theorem Certificate.call {pc : Nat} (cert : Certificate src linked graph named root)
    (inside : n ∈ cert.link.names) (instance_ : instanceOf named n = some i)
    (body : src.definition i.name = some raw) (compiled : graph.findProc? n = some q)
    (fetch : raw.code[pc]? = some (.step (.call name ts args windows) yes no)) :
    let request := ProcInstance.ofCall name ts (raw.decl.params.zip i.types)
    ∃ impl symbol, choose src.bindings request = some impl ∧ linked.selectMethod request = .ok impl ∧
      instanceOf named symbol = some impl ∧ symbol ∈ cert.link.names ∧
      q.code[pc]? = some (.step (.call symbol [] args windows) yes no) := by
  obtain ⟨_,_,_,hi,hs,hq,_,code⟩ := cert.definition inside
  cases Option.some.inj (hi.symm.trans instance_)
  cases Option.some.inj (hs.symm.trans body)
  cases Option.some.inj (hq.symm.trans compiled)
  have atPC := congrArg (fun code : Array (Option Instr) => code[pc]?) code
  simp only [Array.getElem?_map,Array.getElem?_mapIdx,fetch,Option.map_some,instruction] at atPC
  cases hit : q.code[pc]? <;> simp [hit] at atPC
  cases picked : target src linked named (ProcInstance.ofCall name ts (raw.decl.params.zip i.types)) <;> simp [instruction,picked] at atPC
  rename_i sym
  subst_vars
  obtain ⟨impl,chosen,checked,_,roundtrip⟩ := target_selected picked
  obtain ⟨a,b,_,hb,same⟩ := cert.link.valid.pair inside
  cases Option.some.inj (hb.symm.trans compiled)
  obtain ⟨_,_,_,_,assigned,closed⟩ := same
  simp only [identity,Array.map_id] at assigned
  refine ⟨impl,sym,chosen,checked,roundtrip,closed sym ?_,rfl⟩
  apply List.mem_filterMap.mpr
  rw [←assigned]
  exact ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? hit),rfl⟩

/-- Link evidence identifies the original member and its signature for every
    executable worker, including private implementations in other units. -/
theorem Certificate.package (cert : Certificate (packages units) linked graph named root)
    (inside : n ∈ cert.link.names) :
    ∃ u ∈ units, ∃ m ∈ u.members, ∃ i raw q,
      instanceOf named n = some i ∧ m.signature.name = i.name ∧ m.body = some raw ∧
      SameContract m.signature raw.decl ∧ graph.findProc? n = some q ∧
      Link.SameFrame (decl raw.decl i n) q.decl ∧
      q.code.map some = raw.code.mapIdx (instruction (packages units) linked named raw.decl (raw.decl.params.zip i.types)) := by
  obtain ⟨i,raw,q,selected,body,rest⟩ := cert.definition inside
  obtain ⟨u,inU,m,inM,nm,content,header⟩ := package_member body
  exact ⟨u,inU,m,inM,i,raw,q,selected,nm,content,header,rest⟩

end Vive.Compiler.Correspondence.Selection
