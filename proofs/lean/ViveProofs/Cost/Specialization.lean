-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Native
import Vive.Core.TypeGrowth.Pool
import Vive.Core.Check.Growth
import ViveProofs.Cost.Worklist

/-! The specialization reader substitutes whole tuples at each reachable
    call site. Count assignments to the distinct variables of that site,
    so a concrete site contributes one candidate regardless of arity.
    The type pool and candidate lists serve only as finite witnesses. -/
namespace ViveProofs.Cost.Specialization

open Vive.Core Vive.Core.TypeGrowth Vive.Analysis.Reachable

def seeds (roots : List ProcInstance) := roots.flatMap ProcInstance.types

structure Inventory where
  base : List Ty
  forms : List Ty
  edges : List Edge

namespace Inventory

def direct (p : Checked) (es : List Edge) (roots : List ProcInstance) : Inventory :=
  ⟨seeds roots,templates p,es⟩

def levels (v : Inventory) := (stages v.edges).length
def height (v : Inventory) := limit (depths v.base) (depths v.forms) (v.levels+1)
def values (v : Inventory) := pool v.base v.forms v.levels
def count (v : Inventory) := Vive.Core.TypeGrowth.bound (atoms v.base v.forms).length (molds v.forms) v.levels

def target (p : Checked) (c : Call) (env : TypeBindings.Env) : ProcInstance :=
  let instance_ := ProcInstance.ofCall c.1 c.2 env
  (p.methods.select instance_).toOption.getD instance_

def varying (p : Checked) := (unique (sites p)).filter (fun c => !(names c.2).isEmpty)
def fixed (p : Checked) (roots : List ProcInstance) :=
  unique (roots ++ ((sites p).filter (fun c => (names c.2).isEmpty)).map (target p · []))

def candidates (v : Inventory) (p : Checked) (roots : List ProcInstance := []) : List ProcInstance :=
  fixed p roots ++ (varying p).flatMap (fun c => (choices c.2 v.values).map (target p c))

def capacity (v : Inventory) (p : Checked) (roots : List ProcInstance) :=
  (fixed p roots).length + ((varying p).map fun c => v.count ^ (names c.2).length).sum

theorem population (v : Inventory) (p : Checked) (roots) : (v.candidates p roots).length = v.capacity p roots := by
  simp only [candidates,List.length_append,List.length_flatMap,List.length_map,choice_count,values,count_pool,capacity,count]

theorem with_roots (v : Inventory) (p : Checked) (roots) : roots ++ v.candidates p ⊆ v.candidates p roots := by
  intro x mem
  simp only [candidates,fixed,member,List.mem_append,List.nil_append] at *
  exact or_assoc.mpr mem

def Holds (v : Inventory) (inst : ProcInstance) (q : CheckedProc) :=
  let env := q.decl.params.zip inst.types
  Permitted v.base v.forms (stage v.edges) inst.name env ∧
  Fits (depths v.base) (depths v.forms) (stage v.edges) inst.name env

def Admits (v : Inventory) (p : Checked) (inst : ProcInstance) :=
  depths inst.types ≤ v.height ∧ ∃ q, p.findProc? inst.name = some q ∧ v.Holds inst q

theorem candidate {v : Inventory} (fit : v.Holds inst q) (site : c ∈ sites p) (forms : c.2 ⊆ v.forms) :
    target p c (q.decl.params.zip inst.types) ∈ v.candidates p := by
  obtain ⟨env,h,all⟩ := represented (xs := v.values) fun t h n _ m =>
    enlarge (stage_le v.edges (inst.name,n)) (located fit.1 (forms h) m)
  have eq := List.map_congr_left all
  have same : target p c env = target p c (q.decl.params.zip inst.types) := by simp only [target,ProcInstance.ofCall,eq]
  by_cases constant : (names c.2).isEmpty
  · apply List.mem_append_left
    have none_ := List.isEmpty_iff.mp constant
    simp [choices,none_,tuples] at h
    subst env
    simp only [fixed,member,List.nil_append]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨site,constant⟩,same⟩
  apply List.mem_append_right
  have in_ : c ∈ varying p := by simp [varying,site,constant]
  exact List.mem_flatMap.mpr ⟨_,in_,List.mem_map.mpr ⟨env,h,same⟩⟩

private theorem used {ps : List String} {xs : List Ty} (hit : (ps.zip xs).lookup n = some x) : x ∈ xs := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have pos : (n,x) ∈ ps.zip xs := by rw [eq]; simp
  exact (List.of_mem_zip pos).2

theorem root {v : Inventory} {p : Checked} (base : inst.types ⊆ v.base) (owner_ : p.findProc? inst.name = some q) :
    v.Admits p inst := by
  have room (n) : depths inst.types ≤ limit (depths v.base) (depths v.forms) n :=
    Nat.le_trans (depths_le.mpr (fun _ m => depths_le.mp (Nat.le_refl _) _ (base m))) (Nat.le_add_right ..)
  refine ⟨room _,q,owner_,fun _ _ h => from_seed (base (used h)),fun n => ?_⟩
  rw [Ty.subst]
  cases e : (q.decl.params.zip inst.types).lookup n
  · simp [depth]
  · exact depths_le.mp (room _) _ (used e)

theorem afterCall {v : Inventory} {p : Checked} {dst : CheckedProc} (growth : Vive.Core.TypeGrowth.check v.edges = .ok ()) (fit : v.Holds i q) (c : Call)
    (forms : c.2 ⊆ v.forms) (spec : Supplies v.edges i.name c.1 dst.decl.params c.2)
    (found : p.findProc? c.1 = some dst) :
    v.Admits p (ProcInstance.ofCall c.1 c.2 (q.decl.params.zip i.types)) := by
  have width : depths c.2 ≤ depths v.forms := depths_le.mpr fun _ h => depths_le.mp (Nat.le_refl _) _ (forms h)
  have edges (t n) (h : (t,n) ∈ c.2.zip dst.decl.params) : Constrained (stage v.edges) i.name c.1 n t :=
    fun _ _ m => stage_supports growth (spec (emits h m))
  exact ⟨site_height (stage_le _) fit.2 width,_,found,transfer edges fit.1 forms,propagated edges fit.2 width⟩

def Closed (v : Inventory) (p : Checked) :=
  ∀ x, v.Admits p x → ∃ ys, p.methodCallees x = .ok ys ∧ ∀ y ∈ ys, y ∈ v.candidates p ∧ v.Admits p y

theorem closes {p : Checked} (plain : p.methods = []) (growth : Vive.Core.TypeGrowth.check es = .ok ()) (data : Complete p es) :
    (direct p es roots).Closed p := by
  let v := direct p es roots
  intro i ok
  obtain ⟨_,q,found,valid⟩ := ok
  obtain ⟨where_,label⟩ := owner found
  obtain ⟨raw,ran,calls⟩ := data q where_
  refine ⟨_,children plain found ran,fun y h => ?_⟩
  obtain ⟨⟨dst,args⟩,mem,rfl⟩ := List.mem_map.mp h
  have seen := listed where_ ran mem
  have forms : args ⊆ v.forms := fun _ m => List.mem_flatMap.mpr ⟨_,seen,m⟩
  obtain ⟨proc,hit,edges⟩ := calls _ mem _ List.mem_cons_self
  rw [label] at edges
  have used := candidate valid seen forms
  refine ⟨?_,afterCall growth valid (dst,args) forms edges hit⟩
  simpa [target,MethodTable.select,plain,pure,Except.pure,Except.toOption] using used

theorem reachable {v : Inventory} (done : v.Closed p) (start : ∀ x ∈ roots, v.Admits p x) :
    ∃ found, reachableFromRoots roots p.methodCallees = .ok found ∧
      ∀ i ∈ found, i ∈ roots ++ v.candidates p ∧ v.Admits p i := by
  classical
  let allowed := (roots ++ v.candidates p).filter (fun i => decide (v.Admits p i))
  have member (i) : i ∈ allowed ↔ i ∈ roots ++ v.candidates p ∧ v.Admits p i := by simp only [allowed,List.mem_filter,decide_eq_true_eq]
  have seeds : ∀ i ∈ roots, i ∈ allowed := fun i m => (member i).mpr ⟨List.mem_append_left _ m,start i m⟩
  have closed : ∀ i ∈ allowed, ∃ ys, p.methodCallees i = .ok ys ∧ ∀ j ∈ ys, j ∈ allowed := by
    intro i m
    obtain ⟨ys,got,every⟩ := done _ ((member _).mp m).2
    exact ⟨ys,got,fun j h => (member j).mpr ⟨List.mem_append_right _ (every j h).1,(every j h).2⟩⟩
  obtain ⟨xs,ran⟩ := admits_iff_finite_solution.mpr ⟨allowed,seeds,closed⟩
  refine ⟨xs,ran,fun i hi => (member i).mp ?_⟩
  have r := ((reachableFromRoots_exact ran).2.1 _).mp hi
  clear hi
  induction r with
  | root hit => exact seeds _ hit
  | step _ called part ih =>
    obtain ⟨ys,got,all⟩ := closed _ ih
    cases Except.ok.inj (got.symm.trans called)
    exact all _ part

end Inventory

/-- The maximum number of outgoing sites in any source procedure. -/
def fanout (p : Checked) :=
  (p.procs.map fun q => (q.callSites.toOption.getD []).length).foldr max 0

private theorem largest {xs : List Nat} (member : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction member with
  | head => exact Nat.le_max_left ..
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)

private theorem mapped {xs : List α} {f : α → Result β} {ys} (ok : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,h,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    simp [ih h]

private theorem select_size {p : Checked} (ok : p.selectCallees xs = .ok ys) : ys.length = xs.length := by
  unfold Checked.selectCallees at ok
  split at ok
  · cases Except.ok.inj ok; rfl
  · exact mapped ok

def outbound (p : Checked) (n : String) :=
  (((p.findProc? n).bind (fun q => q.callSites.toOption)).getD []).length

theorem outbound_le (p : Checked) (n) : outbound p n ≤ fanout p := by
  unfold outbound
  cases h : p.findProc? n
  · simp
  · exact largest (List.mem_map_of_mem (owner h).1)

theorem branching {p : Checked} (hit : p.methodCallees x = .ok cs) : cs.length = outbound p x.name := by
  unfold Checked.methodCallees at hit
  cases h : p.findProc? x.name with
  | none => rw [h] at hit; contradiction
  | some q =>
    simp only [h] at hit
    obtain ⟨req,run,ok⟩ := Result.bind_ok hit
    obtain ⟨raw,sites,eq⟩ := Result.bind_ok run
    cases Except.ok.inj eq
    have got : p.selectCallees (ProcInstance.atSites raw (q.decl.params.zip x.types)) = .ok cs := by
      cases ran : p.selectCallees _ <;> rw [ran] at ok
      · contradiction
      · exact ok
    rw [select_size got]
    unfold outbound
    rw [h]
    change _ = (q.callSites.toOption.getD []).length
    rw [sites]
    exact List.length_map ..

private def dispatch (p : Checked) (n : String) :=
  if (p.methods.lookup n).isNone then outbound p n else fanout p

private theorem dispatch_le (p : Checked) (c : Call) (env) :
    outbound p (Inventory.target p c env).name ≤ dispatch p c.1 := by
  unfold dispatch
  split
  · rename_i none_
    have empty := Option.isNone_iff_eq_none.mp none_
    simp [Inventory.target,MethodTable.select,ProcInstance.ofCall,empty,pure,Except.pure,Except.toOption]
  exact outbound_le ..

/-- Weight each distinct static target by its source fanout. Only dynamic
    calls need to multiply by the number of parameter assignments. -/
def Inventory.bill (v : Inventory) (p : Checked) (roots : List ProcInstance) (pop : Nat) :=
  roots.length + Worklist.weight (fun i => outbound p i.name - pop) (fixed p roots) +
    Worklist.weight (fun c => v.count ^ (names c.2).length * (dispatch p c.1 - pop)) (varying p)

private theorem bill_le (v : Inventory) (p : Checked) (roots : List ProcInstance) (pop : Nat) :
    roots.length + Worklist.weight (fun i => outbound p i.name - pop) (v.candidates p roots) ≤ v.bill p roots pop := by
  let f := fun c : Call => (choices c.2 v.values).map (Inventory.target p c)
  let charge := fun x : ProcInstance => outbound p x.name - pop
  let fee := fun c : Call => v.count ^ (names c.2).length * (dispatch p c.1 - pop)
  have row (c) : Worklist.weight charge (f c) ≤ fee c := by
    have len : (f c).length = v.count ^ (names c.2).length := by
      simp only [f,List.length_map,choice_count,Inventory.values,count_pool,Inventory.count]
    unfold fee
    rw [←len]
    refine Worklist.weight_le _ _ (fun x m => ?_)
    obtain ⟨env,_,rfl⟩ := List.mem_map.mp m
    exact Nat.sub_le_sub_right (dispatch_le p c env) pop
  have aux (xs : List Call) : Worklist.weight charge (xs.flatMap f) ≤ Worklist.weight fee xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simpa [Worklist.weight_append] using Nat.add_le_add (row x) ih
  unfold Inventory.bill Inventory.candidates
  rw [Worklist.weight_append,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (aux _) _) _

def Inventory.visits (v : Inventory) (p : Checked) (roots : List ProcInstance) :=
  min (v.capacity p roots) (v.bill p roots 0)

/-- Distinct transfers, hash membership probes and maximum pending contexts. -/
def Budget (v : Inventory) (p : Checked) (roots xs : List ProcInstance) :=
  xs.Nodup ∧ (∀ i ∈ xs, depths i.types ≤ v.height) ∧ xs.length ≤ v.visits p roots ∧
  ∃ ok : reachableFromRoots roots p.methodCallees = .ok xs,
    Worklist.Bounded ok (v.bill p roots 0) (v.bill p roots 1)

theorem accounted {v : Inventory} {p : Checked} (run : reachableFromRoots roots p.methodCallees = .ok xs)
    (every : ∀ i ∈ xs, i ∈ roots ++ v.candidates p ∧ v.Admits p i) : Budget v p roots xs := by
  obtain ⟨unique,_,succs⟩ := reachableFromRoots_exact run
  have le (f : ProcInstance → Nat) : Worklist.weight f xs ≤ Worklist.weight f (v.candidates p roots) :=
    Worklist.within unique (fun x h _ => v.with_roots p roots (every x h).1)
  have len : xs.length ≤ v.capacity p roots := by simpa [v.population] using le (fun _ => 1)
  obtain ⟨w,c,exact_,probes,below,peak⟩ := Worklist.reader run
  have upper (pop : Nat) : roots.length + Worklist.weight (fun x => Worklist.degree p.methodCallees x - pop) xs ≤
      v.bill p roots pop := by
    have fee (x) (h : x ∈ xs) : Worklist.degree p.methodCallees x - pop = outbound p x.name - pop := by
      obtain ⟨cs,ran,_⟩ := succs x h
      simp [Worklist.degree,ran,Except.toOption,branching ran]
    rw [Worklist.weight,List.map_congr_left fee]
    exact Nat.le_trans (Nat.add_le_add_left (le _) _) (bill_le ..)
  have probes_ : w.probes ≤ v.bill p roots 0 := by rw [probes]; exact upper 0
  have total : xs.length ≤ v.visits p roots := by unfold Inventory.visits; omega
  exact ⟨unique,fun i h => (every i h).2.1,total,run,w,c,exact_,below,probes_,Nat.le_trans peak (upper 1)⟩

theorem budget {v : Inventory} {p : Checked} (closed : v.Closed p) (seed : ∀ x ∈ roots, v.Admits p x) :
    ∃ xs, Budget v p roots xs := by
  obtain ⟨xs,run,every⟩ := v.reachable closed seed
  exact ⟨xs,accounted run every⟩

/-- The type inventory uses seed types, raw call arguments, and the actual
    growth graph passed to the admission check. -/
def inventory (p : Checked) (roots : List ProcInstance) := Inventory.direct p (nativeGraph p) roots

def Bounded (p : Checked) (roots xs : List ProcInstance) :=
  Budget (inventory p roots) p roots xs

def Named (p : Checked) (roots : List ProcInstance) := ∀ x ∈ roots, ∃ q, p.findProc? x.name = some q

theorem direct {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ())
    (init : Named p roots) : ∃ xs, Bounded p roots xs := by
  obtain ⟨raw,ran⟩ := extracted ok
  refine budget (Inventory.closes plain ran (collected raw)) (fun x hx => ?_)
  obtain ⟨q,hit⟩ := init x hx
  exact Inventory.root (fun _ h => List.mem_flatMap.mpr ⟨_,hx,h⟩) hit

private def byName (p : Checked) (i : ProcInstance) : Result (List ProcInstance) := do
  let some q := p.proceduresByName[i.name]? | throw s!"unknown procedure '{i.name}'"
  p.selectCallees (← q.calleesAt i.types)

private theorem same {p : Checked} : byName p i = .ok cs ↔ p.methodCallees i = .ok cs := by
  simp only [byName,Typing.Contracts.indexed,Checked.methodCallees]
  cases p.findProc? i.name
  · rfl
  rename_i q
  dsimp only
  cases q.calleesAt i.types
  · rfl
  rename_i cs
  change p.selectCallees cs = .ok _ ↔ (p.selectCallees cs).mapError _ = .ok _
  cases p.selectCallees cs <;> simp [Except.mapError]

/-- The indexed reader and the diagnostic reader have the same successful
    transfers, hence visit the same distinct instances in the same order. -/
theorem indexed_iff {p : Checked} :
    p.instancesFrom roots = .ok xs ↔ reachableFromRoots roots p.methodCallees = .ok xs := by
  change reachableFromRoots roots (byName p) = .ok xs ↔ _
  exact ⟨fun h => reachableFromRoots_transport h (fun _ _ _ => same.mp),
    fun h => reachableFromRoots_transport h (fun _ _ _ => same.mpr)⟩

/-- Ordinary procedures can share and recurse at arbitrary generic tuples.
    The growth test ensures that this compiler traversal succeeds for any
    roots whose procedure names exist, even with repeated roots. -/
theorem instances {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ())
    (init : Named p roots) : ∃ xs, p.instancesFrom roots = .ok xs ∧ Bounded p roots xs := by
  obtain ⟨xs,h⟩ := direct plain ok init
  obtain ⟨run,_⟩ := h.2.2.2
  exact ⟨xs,indexed_iff.mpr run,h⟩

theorem entry {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ())
    (known : p.findProc? name = some q) :
    ∃ xs, p.reachableInstances name = .ok xs ∧ Bounded p [⟨name,[]⟩] xs :=
  instances plain ok (fun _ m => by cases List.mem_singleton.mp m; exact ⟨q,known⟩)

def ordinary (p : Checked) := p.procs.filterMap fun q =>
  if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none

theorem named (p : Checked) : Named p (ordinary p) := by
  intro i mem
  obtain ⟨q,h,eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> try contradiction
  cases Option.some.inj eq
  simp only [Checked.findProc?_eq,←Option.isSome_iff_exists,List.find?_isSome]
  exact ⟨q,h,by simp⟩

theorem ordinary_search {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ()) :
    ∃ xs, p.methodInstances true = .ok xs ∧ Bounded p (ordinary p) xs := by
  obtain ⟨xs,h⟩ := direct plain ok (named p)
  obtain ⟨run,_⟩ := h.2.2.2
  refine ⟨xs,?_,h⟩
  simpa [Checked.methodInstances,plain,ordinary] using run

/-- The source checker discharges the procedure growth premise. -/
theorem checked (ok : Vive.Core.check program = .ok p) (plain : p.methods = []) (init : Named p roots) :
    ∃ xs, p.instancesFrom roots = .ok xs ∧ Bounded p roots xs :=
  instances plain (check_growth ok) init

end ViveProofs.Cost.Specialization
