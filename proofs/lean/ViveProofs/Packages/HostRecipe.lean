-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Placement
import ViveProofs.Packages.WorkerRecipe
import Vive.Analysis.Postorder.Closure
import Vive.Core.Reference.Primitive

/-! VC-013/017. A host wrapper preserves the requested external name and
    entry bounds. An inline C header contains eligible definitions and explicit
    links. The closure follows resident callbacks and stops at linked workers. -/
namespace ViveProofs.Packages.HostRecipe
open Vive.Core Vive.Compiler.Package Vive.Analysis.Reachable

/-- Empty initialization succeeds without spending a request, under any memory policy. -/
theorem empty_store (op : Op) (h : ZeroConstruction.emptyStore? op = some i) :
    Reference.runOp cfg slots m op = .ok ⟨true,slots.set! i
      (some (if op matches .init .. then .buffer 0 #[] else .indexed 0 #[])), m⟩ := by
  unfold ZeroConstruction.emptyStore? at h
  split at h <;> cases h <;> rfl

def procedure (l : Placement) (n : String) := l.workers.byName[n]!
def body (l : Placement) (n : String) := Body.pack (procedure l n)
def root (l : Placement) (entry : Export) := l.workers.exportRoot entry
def callsTo (l : Placement) (entry : Export) (n : String) : Result (List String) :=
  .ok (l.headerTargets (root l entry) n)
def included (l : Placement) (entry : Export) (n : String) := l.headerSource (root l entry) n
theorem included_name (h : Layout.Derived l p es trusted summaries objects archive closed selection) :
    (included l entry n).decl.name = (procedure l n).decl.name := by
  unfold included Placement.headerSource
  split
  · obtain ⟨_,_,fact⟩ := h.facts
    cases leaf : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl with
    | some _ => rw [(fact n).installed (by simp [leaf])]; rfl
    | none =>
      obtain ⟨abi,_,shape⟩ := (fact n).defined leaf
      rw [shape]
      change (clientSignature (Admission.header (procedure l n).decl)).name = _
      unfold clientSignature
      dsimp only [Id.run]
      repeat' first | rfl | split
  · rfl

theorem headerLinks_iff : n ∈ headerLinks bs ↔
    ∃ b ∈ bs, b.decl.name = n ∧ ∃ w, b.decl.nativeLeaf = some (.linked w) := by
  unfold headerLinks
  rw [List.mem_filterMap]
  apply exists_congr
  intro b
  cases b.decl.nativeLeaf with
  | none => simp
  | some leaf => cases leaf <;> simp

def Needed (l : Placement) (entry : Export) := Reach [root l entry] (callsTo l entry)

def Local (leaf : Option NativeLeaf) :=
  leaf = none ∨ (∃ op, leaf = some (.ambient op)) ∨ (∃ variants, leaf = some (.assembly variants)) ∨
    (∃ address extent, leaf = some (.region address extent)) ∨
    (∃ member, leaf = some (.indirect member)) ∨ ∃ symbol, leaf = some (.external symbol)

def Provider (l : Placement) (entry : Export) (n : String) :=
  if l.headerLink (root l entry) n then
    ∃ worker, (included l entry n).decl.nativeLeaf = some (.linked worker) ∧ worker.banks = false
  else Local (procedure l n).decl.nativeLeaf

def Values (l : Placement) (entry : Export) (n : String) :=
  let q := included l entry n
  q.headerStores ∧ ∀ item ∈ q.decl.slots.zipIdx,
    headerType l.workers.graph (n == root l entry && item.2 < q.decl.args.length) item.1.ty

def Eligible (l : Placement) (entry : Export) (n : String) :=
  let q := procedure l n
  Provider l entry n ∧ Values l entry n ∧ saves l.closed q = false ∧ (l.convention.flags.getD n 0 &&& 12 == 0)

def Stateless (l : Placement) (entry : Export) (n : String) :=
  let q := procedure l n
  Provider l entry n ∧ Values l entry n ∧ saves l.closed q = false ∧
    ¬Environment.Requires l.workers.graph n 2 ∧ ¬Environment.Requires l.workers.graph n 3

variable {l : Placement} {entry : Export} {bs : List Body}

private theorem local_iff (leaf : Option NativeLeaf) : leaf.all (· matches .ambient _ | .assembly _ | .region .. | .indirect _ | .external _) ↔ Local leaf := by
  cases leaf with
  | none => simp [Local]
  | some q => cases q <;> simp [Local]

theorem eligible_iff (h : Layout.Derived l p es trusted summaries objects archive closed selection) :
    Eligible l entry n ↔ Stateless l entry n := by
  simp only [Eligible,Stateless,h.convention.flags,Layout.flags,Environment.stateless_iff]

private theorem slot_iff : checkHeaderSlot g context formal arity item = .ok () ↔
    headerType g (formal && item.2 < arity) item.1.ty := by
  unfold checkHeaderSlot
  dsimp only
  split <;> simp_all [pure,Except.pure,throw]

private def read (l : Placement) (entry : Export) (n : String) := l.headerBody entry.symbol (root l entry) n

private theorem gates (allowed forwards stateless : Bool) (slots : Result _root_.Unit) (src b : Body)
    (missing direct runtime : String) :
    (if allowed then
      if forwards then slots >>= (fun _ => if stateless then Except.ok src else .error runtime)
      else .error direct
    else .error missing) = .ok b ↔ (allowed ∧ (forwards ∧ slots = .ok ()) ∧ stateless) ∧ b = src := by
  cases allowed <;> cases forwards <;> cases slots <;> cases stateless <;> simp [bind,Except.bind,eq_comm]

private theorem read_iff (n : String) (b : Body) : read l entry n = .ok b ↔ Eligible l entry n ∧ b = included l entry n := by
  let q := procedure l n
  let src := included l entry n
  let allowed := if l.headerLink (root l entry) n then src.headerWorker
    else q.decl.nativeLeaf.all (· matches .ambient _ | .assembly _ | .region .. | .indirect _ | .external _)
  let proc := (l.workers.index.instances[n]?).map (·.name) |>.getD n
  let context := s!"{entry.symbol} cannot inline '{proc}'"
  let slots := src.decl.slots.zipIdx.forM (checkHeaderSlot l.workers.graph context (n == root l entry) src.decl.args.length)
  let stateless := !saves l.closed q && (l.convention.flags.getD n 0) &&& 12 == 0
  have provider : allowed ↔ Provider l entry n := by
    unfold allowed Provider
    split
    · cases h : (included l entry n).decl.nativeLeaf with
      | none => simp [src,h,Body.headerWorker]
      | some leaf => cases leaf <;> simp [src,h,Body.headerWorker]
    · exact local_iff _
  have fields : src.headerStores ∧ slots = .ok () ↔ Values l entry n := by
    simp only [slots,visits,slot_iff,Values,src]
  have state : stateless ↔ saves l.closed q = false ∧ (l.convention.flags.getD n 0 &&& 12 == 0) := by
    simp only [stateless,Bool.and_eq_true,Bool.not_eq_true']
  change (if allowed then
      if src.headerStores then slots >>= (fun _ => if stateless then Except.ok src else .error _) else .error _
    else .error _) = .ok b ↔ (Provider l entry n ∧ Values l entry n ∧ _) ∧ b = src
  rw [←provider,←fields,←state]
  exact gates ..

private theorem includes (ns : List String) :
    ns.mapM (read l entry) = .ok bs ↔ (∀ n ∈ ns, Eligible l entry n) ∧ bs = ns.map (included l entry) :=
  mapM_value read_iff ns

def Header (l : Placement) (entry : Export) (bs : List Body) :=
  if entry.headerInline then
    ∃ order, Scan (callsTo l entry) [root l entry] [] order ∧ (∀ n ∈ order, Eligible l entry n) ∧ bs = order.map (included l entry)
  else bs = []

theorem header_iff : l.inlineBodies entry = .ok bs ↔ Header l entry bs := by
  unfold Placement.inlineBodies Header
  cases h : entry.headerInline
  · simp [pure,Except.pure,eq_comm]
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    change (reachableFromRoots [root l entry] (callsTo l entry) >>= fun xs => xs.mapM (read l entry)) = .ok bs ↔ _
    constructor
    · intro ran
      obtain ⟨order,walk,hit⟩ := Result.bind_ok ran
      exact ⟨order,reachableFromRoots_scan walk,(includes order).mp hit⟩
    · rintro ⟨order,walk,all⟩
      rw [result_of_scan walk]
      exact (includes order).mpr all

theorem Header.inlined (h : Header l entry bs) (request : entry.headerInline) :
    (∀ n, Needed l entry n → Eligible l entry n) ∧ (∀ b, b ∈ bs ↔ ∃ n, Needed l entry n ∧ included l entry n = b) := by
  simp only [Header,request,↓reduceIte] at h
  obtain ⟨order,scan,valid,rfl⟩ := h
  have exact_ := (reachableFromRoots_exact (result_of_scan scan)).2.1
  exact ⟨fun n path => valid n ((exact_ n).mpr path),by simp [exact_,Needed]⟩

theorem admissible : (∃ bs, l.inlineBodies entry = .ok bs) ↔ (entry.headerInline → ∀ n, Needed l entry n → Eligible l entry n) := by
  constructor
  · rintro ⟨bs,hit⟩ asked
    exact ((header_iff.mp hit).inlined asked).1
  · intro accepts
    by_cases ask : entry.headerInline
    · obtain ⟨order,ok⟩ := Contents.bounded l.workers.byName l.dependencies [root l entry]
        (l.headerTargets (root l entry)) (by
          intro n k hit
          unfold Placement.headerTargets at hit
          split at hit
          · cases hit
          · exact hit)
      refine ⟨order.map (included l entry),header_iff.mpr ?_⟩
      simp only [Header,ask,↓reduceIte]
      exact ⟨order,reachableFromRoots_scan ok,fun n m => accepts ask n (((reachableFromRoots_exact ok).2.1 n).mp m),rfl⟩
    · exact ⟨[],header_iff.mpr (by simp [Header,ask])⟩

def wrapper (l : Placement) (entry : Export) :=
  let n := root l entry
  if l.boundaries.contains n then (l.facts.read n).body else body l n

def owner (l : Placement) (entry : Export) := (procedure l (root l entry)).decl.args.head?.any (·.ty == .owner)

structure Wrapper (l : Placement) (e : Export) (r : Recipe) (uses : UnitReads) : Prop where
  bodies : r.bodies = if !l.boundaries.contains (root l e) && e.headerInline then r.inlineBodies else [wrapper l e]
  residents : r.residents = headerResidents l.workers.graph.residentEdits (r.inlineBodies.map (·.decl.name))
  imports : r.imports = []
  effects : r.effects = if (wrapper l e).decl.nativeLeaf.isSome then [(root l e,(l.facts.read (root l e)).effects)] else []
  ownsEntry : uses.ownsEntry = false
  reads : uses.bodies = if e.headerInline then r.inlineBodies.map (·.decl.name)
    else if l.boundaries.contains (root l e) then [] else [root l e]
  boundaries : uses.boundaries = (if l.boundaries.contains (root l e) then [root l e] else []) ++ headerLinks r.inlineBodies
  prices : uses.prices = []

structure Certificate (l : Placement) (o : RecipeOptions) (e : Export) (r : Recipe) (uses : UnitReads) : Prop where
  symbol : r.symbol = e.symbol
  entry : r.root = root l e
  host : r.host = true
  ranges : r.entryRanges = e.entryRanges
  callSite : r.callSite = e.callSite
  boundCall : r.boundCall = e.boundCall
  fresh : r.freshBanks = true
  flags : r.flags = l.convention.flags.getD (root l e) 0
  runtime : r.runtime ↔ l.convention.runtime (root l e) ∨ owner l e
  optimize : r.optimize = o.optimize
  debug : r.debugDirs? = o.debugDirs?
  state : r.stateTypes =
    let exposed := headerStores r.records (wrapper l e).decl r.inlineBodies
    if l.hostDefinition e then (exposed ++ WorkerRecipe.handles r.records r.bodies).eraseDups
    else exposed
  header : Header l e r.inlineBodies
  records : recordsFor l.workers.graph (WorkerRecipe.types (r.bodies ++ r.inlineBodies)) = .ok r.records
  contents : if l.hostDefinition e then
      ∃ w order, WorkerRecipe.Certificate l o (root l e) w uses order ∧
        r.bodies = w.bodies ∧ r.residents = w.residents ∧ r.imports = w.imports ∧ r.effects = w.effects
    else Wrapper l e r uses

open Vive.Analysis.Postorder in
private theorem appendVisited (v : Visit next path roots done c out d) (seen : extra ⊆ out) :
    Visit next path (roots ++ extra) done c out d := by
  induction v with
  | finish =>
    induction extra with
    | nil => exact .finish
    | cons x xs ih => exact .reuse (seen (.head _)) (ih (fun _ m => seen (.tail _ m)))
  | reuse known _ ih => exact .reuse known (ih seen)
  | cycle fresh pending _ ih => exact .cycle fresh pending (ih seen)
  | expand fresh pending read subtree _ _ ih => exact .expand fresh pending read subtree (ih seen)

/-- Repeating the header closure cannot add a type or change its order. -/
private theorem repeated (ran : recordsFor g types = .ok rs) :
    recordsFor g (types ++ types) = .ok rs := by
  obtain ⟨ts,reachable,result⟩ := Result.bind_ok ran
  obtain ⟨⟨out,d⟩,walk,rest⟩ := Result.bind_ok reachable
  have v := Vive.Analysis.Postorder.ofRoots_visit walk
  have all : types ⊆ out := fun _ h => (v.covers h).resolve_right (by simp)
  have both := Vive.Analysis.Postorder.ofRoots_iff.mpr (appendVisited v all)
  unfold recordsFor Native.reachableTypes
  rw [both]
  cases rest
  exact result

private theorem wrapperTypes {inside : Bool}
    (ran : recordsFor g (WorkerRecipe.types (if inside then bs else wrapper_ :: bs)) = .ok rs) :
    recordsFor g (WorkerRecipe.types ((if inside then bs else [wrapper_]) ++ bs)) = .ok rs := by
  cases inside
  · exact ran
  · simp only [if_true,WorkerRecipe.types,List.flatMap_append]
    exact repeated ran

theorem built (ran : buildHost l o entry = .ok (r,uses)) : Certificate l o entry r uses := by
  unfold buildHost hostFrom at ran
  cases h : l.hostDefinition entry <;> simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at ran
  · obtain ⟨p,ok,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨bs,header,more⟩ := Result.bind_ok ok
    obtain ⟨records,have_,done⟩ := Result.bind_ok more
    cases done
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Bool.or_eq_true_iff,rfl,rfl,?_,header_iff.mp header,wrapperTypes have_,?_⟩
    · simp only [h,Bool.false_eq_true,↓reduceIte,wrapper,root,body,procedure]
      cases l.boundaries.contains (l.workers.exportRoot entry) <;> rfl
    · simp only [h,Bool.false_eq_true,↓reduceIte]
      refine ⟨?_,rfl,rfl,?_,rfl,?_,?_,rfl⟩ <;>
        simp only [wrapper,root,body,procedure] <;> cases l.boundaries.contains (l.workers.exportRoot entry) <;> rfl
  · simp only [pure_bind] at ran
    obtain ⟨⟨w,u⟩,ok,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨order,worker⟩ := WorkerRecipe.built ok
    have conditions := h
    simp only [Placement.hostDefinition,Bool.and_eq_true,Bool.not_eq_true'] at conditions
    obtain ⟨⟨external,direct⟩,_⟩ := conditions
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,worker.flags,Bool.or_eq_true_iff,worker.optimize,worker.debug,?_,?_,?_,?_⟩
    · simp only [h,wrapper,root,body,procedure,direct,Bool.false_eq_true,↓reduceIte,worker.header,worker.state]
      rfl
    · simpa [Header,external] using worker.header
    · simpa only [worker.header,List.append_nil] using worker.records
    · simp only [h,↓reduceIte]
      exact ⟨w,order,worker,rfl,rfl,rfl,rfl⟩

end ViveProofs.Packages.HostRecipe
