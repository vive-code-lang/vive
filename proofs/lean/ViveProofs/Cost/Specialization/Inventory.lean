-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Specialization.Origins
import ViveProofs.Cost.Worklist

/-! The number of assignments at a call site is bounded by a product
    of cardinalities, one for each distinct source parameter used in
    its arguments. Weight a candidate by its target's call count to
    bound probes, and by the net increase to bound pending space. -/
namespace ViveProofs.Cost.Specialization

open Vive.Core Vive.Core.TypeGrowth Vive.Analysis.Reachable
open ViveProofs.Packages.Instances (Needed)
open Origins (Site)
open Worklist (weight)

def target (p : Checked) (c : Call) (env : TypeBindings.Env) : ProcInstance :=
  let instance_ := ProcInstance.ofCall c.1 c.2 env
  (p.methods.select instance_).toOption.getD instance_


def varying (p : Checked) := (Origins.requests p).filter fun c => !(names c.2.2).isEmpty

def fixed (p : Checked) (roots : List ProcInstance) :=
  unique (roots ++ ((Origins.requests p).filter (fun c => (names c.2.2).isEmpty)).map (fun c => target p c.2 []))

def values (p : Checked) (roots : List ProcInstance) (es : List Edge) :=
  Values.domain (Origins.rules p roots es) (stages es).length

def counts (p : Checked) (roots : List ProcInstance) (es : List Edge) :=
  Values.width (Origins.keys p) (Origins.rules p roots es) (stages es).length

theorem length_value (p roots es k) : (values p roots es k).length = counts p roots es k := Values.size ..

def possibilities (p : Checked) (options : Vertex → List Ty) (s : Site) :=
  (contexts (fun n => options (s.1,n)) (names s.2.2)).map (target p s.2)

def candidates (p : Checked) (roots : List ProcInstance) (es : List Edge) :=
  fixed p roots ++ (varying p).flatMap (possibilities p (values p roots es))

theorem candidate {p : Checked} (fit : Origins.Inside p roots es inst)
    (site : (inst.name,c) ∈ Origins.requests p) :
    target p c (Origins.bindings p inst) ∈ candidates p roots es := by
  have ok (n) (_m : n ∈ names c.2) : (Ty.var n).subst (Origins.bindings p inst) ∈ values p roots es (inst.name,n) :=
    Values.enlarge (stage_le es _) (fit n (Typing.Nominals.self _))
  obtain ⟨env,h,all⟩ := represent ok
  have eq := List.map_congr_left all
  have same : target p c env = target p c (Origins.bindings p inst) := by simp only [target,ProcInstance.ofCall,eq]
  by_cases known : (names c.2).isEmpty
  · apply List.mem_append_left
    simp [contexts,List.isEmpty_iff.mp known] at h
    subst env
    simp only [fixed,member]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨site,known⟩,same⟩)
  apply List.mem_append_right
  have in_ : (inst.name,c) ∈ varying p := by simp [varying,site,known]
  exact List.mem_flatMap.mpr ⟨_,in_,List.mem_map.mpr ⟨env,h,same⟩⟩

theorem member_of {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (wanted : Needed p roots i) : i ∈ candidates p roots (nativeGraph p) := by
  cases wanted with
  | root m => exact List.mem_append_left _ (by simp [fixed,m])
  | call parent edge =>
    have shape := (Origins.held keys growth parent).types
    obtain ⟨r,⟨q,hit,n,ts,invoked,rfl⟩,sel⟩ := edge
    obtain ⟨where_,who⟩ := owner hit
    obtain ⟨cs,read_,_⟩ := collected (extracted growth).1 q where_
    have item := Origins.present where_ read_ ((CheckedProc.callSites_iff read_).mpr invoked)
    rw [who] at item
    have out := candidate shape item
    simpa only [target,Origins.bindings,Origins.params_eq hit,Packages.Resolution.requested sel,Except.toOption,
      Option.getD_some] using out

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


def implementations (b : ProcedureBindings) :=
  b.targets.map Prod.snd ++ b.receivers.map Prod.snd ++ b.families.map fun x => x.2.target

private theorem impl {row : ProcedureBindings} (stored : Packages.Resolution.Stored row i)
    (sel : Packages.Resolution.Selects i ts dst) : dst.name ∈ implementations row := by
  unfold implementations
  cases sel with
  | tuple => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (Packages.Resolution.lookup_mem stored)))
  | receiver => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (Packages.Resolution.lookup_mem stored)))
  | family => exact List.mem_append_right _ (List.mem_map_of_mem (Packages.Resolution.lookup_mem stored))

def price (p : Checked) (n : String) :=
  ((n :: implementations (Packages.Resolution.get p.methods n)).map (outbound p)).foldr max 0

theorem dispatch_le (p : Checked) (c : Call) (env) : outbound p (target p c env).name ≤ price p c.1 := by
  have use_ : (target p c env).name ∈ c.1 :: implementations (Packages.Resolution.get p.methods c.1) := by
    unfold target
    dsimp only
    cases hit : p.methods.select (ProcInstance.ofCall c.1 c.2 env)
    · exact List.mem_cons_self
    rcases Packages.Resolution.chosen hit with rfl | ⟨_,stored,sel⟩
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (impl stored sel)
  exact largest (List.mem_map_of_mem use_)

structure Group where
  copies : Nat
  degree : Nat

def group (p : Checked) (size_ : Vertex → Nat) (s : Site) : Group :=
  ⟨Values.combinations size_ s.1 s.2.2,price p s.2.1⟩

def groups (p : Checked) (roots : List ProcInstance) (es : List Edge) :=
  let size_ := counts p roots es
  (fixed p roots).map (fun i => Group.mk 1 (outbound p i.name)) ++ (varying p).map (group p size_)

def Group.cost (pop : Nat) (g : Group) := g.copies * (g.degree - pop)

structure Inventory where
  visits : Nat
  probes : Nat
  pending : Nat
  height : Nat
  deriving Repr

def inventory (p : Checked) (roots : List ProcInstance) : Inventory :=
  let es := nativeGraph p
  let xs := groups p roots es
  let queries := roots.length + weight (Group.cost 0) xs
  { visits := min (weight Group.copies xs) queries, probes := queries,
    pending := roots.length + weight (Group.cost 1) xs, height := Origins.height p roots es }

theorem copies_eq (p roots es s) :
    (possibilities p (values p roots es) s).length = (group p (counts p roots es) s).copies := by
  simp only [possibilities,group,Values.combinations,List.length_map,context_count,length_value]

private theorem charge (p roots es) (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j) :
    weight (fun x => f (outbound p x.name)) (candidates p roots es) ≤
      weight (fun g => g.copies * f g.degree) (groups p roots es) := by
  let one := fun x : ProcInstance => f (outbound p x.name)
  let bill := fun g : Group => g.copies * f g.degree
  let row := group p (counts p roots es)
  let vals := possibilities p (values p roots es)
  have constant (xs : List ProcInstance) : weight one xs = weight bill (xs.map fun i => Group.mk 1 (outbound p i.name)) := by
    induction xs <;> simp_all [one,bill]
  have step (s) : weight one (vals s) ≤ bill (row s) := by
    unfold bill row
    rw [←copies_eq]
    apply Worklist.weight_le
    intro x h
    obtain ⟨env,_,rfl⟩ := List.mem_map.mp h
    exact mono _ _ (dispatch_le p s.2 env)
  have many (sites : List Site) : weight one (sites.flatMap vals) ≤ weight bill (sites.map row) := by
    induction sites with
    | nil => simp
    | cons s rest ih => simpa [Worklist.weight_append] using Nat.add_le_add (step s) ih
  unfold candidates groups
  rw [Worklist.weight_append,Worklist.weight_append]
  exact Nat.add_le_add (Nat.le_of_eq (constant _)) (many _)

private theorem weight_mono {xs : List α} (h : ∀ x ∈ xs, f x ≤ g x) : weight f xs ≤ weight g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add a (ih b)

def Counted (v : Inventory) (run : reachableFromRoots roots next = .ok (xs : List ProcInstance)) :=
  xs.Nodup ∧ (∀ i ∈ xs, depths i.types ≤ v.height) ∧ xs.length ≤ v.visits ∧ Worklist.Bounded run v.probes v.pending

theorem accounted {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (run : reachableFromRoots roots next = .ok xs) (covered : ∀ i ∈ xs, Needed p roots i)
    (bounded : ∀ i ∈ xs, Worklist.degree next i ≤ outbound p i.name) : Counted (inventory p roots) run := by
  let es := nativeGraph p
  let gs := groups p roots es
  obtain ⟨unique,_,_⟩ := reachableFromRoots_exact run
  have paid (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j) :
      weight (fun i => f (Worklist.degree next i)) xs ≤ weight (fun g => g.copies * f g.degree) gs := by
    let cost := fun x : ProcInstance => f (outbound p x.name)
    have cap : weight cost xs ≤ weight cost (candidates p roots es) :=
      Worklist.within unique (fun i m _ => member_of keys growth (covered i m))
    exact Nat.le_trans (weight_mono (fun i h => mono _ _ (bounded i h))) (Nat.le_trans cap (charge p roots es f mono))
  have qty : xs.length ≤ weight Group.copies gs := by simpa using paid (fun _ => 1) (fun _ _ _ => Nat.le_refl _)
  have costs pop : weight (fun i => Worklist.degree next i - pop) xs ≤ weight (Group.cost pop) gs :=
    paid (·-pop) (fun _ _ h => Nat.sub_le_sub_right h pop)
  obtain ⟨w,c,exact_,probes,below,peak⟩ := Worklist.reader run
  have calls : w.probes ≤ roots.length + weight (Group.cost 0) gs := by
    rw [probes]; exact Nat.add_le_add_left (costs 0) _
  have limit_ : xs.length ≤ (inventory p roots).visits := by
    change _ ≤ min (weight Group.copies gs) (roots.length + weight (Group.cost 0) gs)
    omega
  exact ⟨unique,fun i m => (Origins.held keys growth (covered i m)).depth,limit_,w,c,exact_,below,calls,
    Nat.le_trans peak (Nat.add_le_add_left (costs 1) _)⟩

end ViveProofs.Cost.Specialization
