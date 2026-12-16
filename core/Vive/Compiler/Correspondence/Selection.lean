-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link
import Vive.Compiler.Correspondence.Physical
import Vive.Compiler.Correspondence.Selection.Instruction
import Vive.Core.SSA.Builder

/-! Certify an exact link of selected workers and interpret their
    execution with the admitted definitions and concrete call targets. -/
namespace Vive.Compiler.Correspondence.Selection
open Core Reference

/-- A changed word literal comes from the same typed stride or layout
    query before and after substitution. -/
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
        (TypeExpr.read (SourceSlots.operandLabel spelling)).isOk ∧ row.resolvedCall = some [t] ∧
        TypeLayout.measure src.records t query = .ok old ∧
        TypeLayout.measure src.records (t.subst args) query = .ok value)) := by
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
    obtain ⟨before,source,rfl⟩ := ObjectShape.layoutOf_ok.mp (Result.toOption_ok.mp hb)
    obtain ⟨after,target,rfl⟩ := ObjectShape.layoutOf_ok.mp (Result.toOption_ok.mp ha)
    refine ⟨line,out,edge,row,suffix,Result.toOption_ok.mp dest,
      .inl ⟨view,index,w,t,before,after,words,Result.toOption_ok.mp input,ty,source,was,target,?_⟩⟩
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
    exact ⟨line,out,edge,row,suffix,Result.toOption_ok.mp dest,
      .inr ⟨q,spell,t,words,spelled,typed,Result.toOption_ok.mp before,Result.toOption_ok.mp after⟩⟩

/-- A literal changed by specialization had its own SSA identity in the template. -/
theorem specializedLiteral_result
    (made : specializedLiteral src d (d.params.zip types) pc dst old = some value) (changed : old ≠ value) :
    SSA.Builder.literalValue (SSA.Builder.deferredResult d) pc dst old = .result pc dst true := by
  obtain ⟨row,_,_,found,_,_,stride | layout⟩ := specializedLiteral_changed made changed
  · obtain ⟨_,_,_,_,_,_,words,_⟩ := stride
    simp [SSA.Builder.literalValue,SSA.Builder.deferredResult,SSA.Builder.deferredRow,found,words]
  · obtain ⟨query,_,_,words,_⟩ := layout
    have known := Source.LayoutQuery.fromOp?_iff.mpr (rfl : query.op = query.op)
    have distinct : query.op ≠ "read.place" := by cases query <;> decide
    simp [SSA.Builder.literalValue,SSA.Builder.deferredResult,SSA.Builder.deferredRow,found,words,known,distinct]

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
  rw [physical_code]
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
    concrete call keeps the ordered actuals, bounds and two continuations.
    The reverse symbol lookup prevents merging distinct typed targets. -/
theorem Certificate.call {pc : Nat} (cert : Certificate src linked graph named root)
    (inside : n ∈ cert.link.names) (instance_ : instanceOf named n = some i)
    (body : src.definition i.name = some raw) (compiled : graph.findProc? n = some q)
    (fetch : raw.code[pc]? = some (.step (.call name ts args windows) yes no)) :
    let request := ProcInstance.ofCall name ts (raw.decl.params.zip i.types)
    ∃ impl symbol, choose src.bindings request = some impl ∧ linked.selectMethod request = .ok impl ∧
      instanceOf named symbol = some impl ∧ symbol ∈ cert.link.names ∧
      ∃ projected, specializedWindows src raw.decl (raw.decl.params.zip i.types) args windows = some projected ∧
        q.code[pc]? = some (.step (.call symbol [] args projected) yes no) := by
  obtain ⟨_,_,_,hi,hs,hq,_,code⟩ := cert.definition inside
  cases Option.some.inj (hi.symm.trans instance_)
  cases Option.some.inj (hs.symm.trans body)
  cases Option.some.inj (hq.symm.trans compiled)
  have atPC := congrArg (fun code : Array (Option Instr) => code[pc]?) code
  simp only [Array.getElem?_map,Array.getElem?_mapIdx,fetch,Option.map_some,instruction] at atPC
  cases hit : q.code[pc]? <;> simp [hit] at atPC
  cases sized : specializedWindows src raw.decl (raw.decl.params.zip i.types) args windows <;> simp [instruction,sized] at atPC
  cases picked : target src linked named (ProcInstance.ofCall name ts (raw.decl.params.zip i.types)) <;> simp [instruction,picked] at atPC
  rename_i sym
  subst_vars
  obtain ⟨impl,chosen,checked,_,roundtrip⟩ := target_selected picked
  obtain ⟨a,b,_,hb,same⟩ := cert.link.valid.pair inside
  cases Option.some.inj (hb.symm.trans compiled)
  obtain ⟨_,_,_,_,assigned,closed,_⟩ := same
  simp only [identity,Array.map_id] at assigned
  refine ⟨impl,sym,chosen,checked,roundtrip,closed sym ?_,_,rfl,rfl⟩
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
