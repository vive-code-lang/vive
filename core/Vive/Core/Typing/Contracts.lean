-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Inference
import Vive.Core.Typing.Growth
import Vive.Analysis.Indexed.Array

/-! Structural permissions follow nominal components. An aliased scalar
    or storage bank follows the formals to which it is forwarded. -/
namespace Vive.Core.Typing
namespace Contracts

open Analysis.Reachable

section
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α]

private def close (roots : List α) (next : α → List α) : Except Failure (Std.HashSet α) :=
  ((reachableFromRoots roots (fun x => .ok (next x))).mapError (Certification.Failure.mk "" none)).map Std.HashSet.ofList

private theorem finishes {roots allowed : List α} {next : α → List α}
    (seeds : roots ⊆ allowed) (closed : ∀ k ∈ allowed, next k ⊆ allowed) :
    ∃ s, close roots next = .ok s := by
  obtain ⟨xs,ran⟩ := (admits_iff_finite_solution (roots := roots) (callees := fun x => .ok (next x))).mpr
    ⟨allowed,seeds,fun x h => ⟨_,rfl,closed x h⟩⟩
  exact ⟨Std.HashSet.ofList xs,by rw [close,ran]; rfl⟩

private def Contains (s : Std.HashSet α) (xs : List α) := ∀ x ∈ xs, x ∈ s
private def Follows (s : Std.HashSet α) (next : α → List α) := ∀ x ∈ s, Contains s (next x)

private theorem minimum {s : Std.HashSet α} (seeds : Contains s roots) (h : Follows s next) :
    ∃ t, close roots next = .ok t ∧ Contains t roots ∧ Follows t next ∧ ∀ x ∈ t, x ∈ s := by
  obtain ⟨xs,ran⟩ := (admits_iff_finite_solution (roots := roots) (callees := fun x => .ok (next x))).mpr
    ⟨s.toList,fun r hr => Std.HashSet.mem_toList.mpr (seeds r hr),fun x hx =>
      ⟨_,rfl,fun y hy => Std.HashSet.mem_toList.mpr (h x (Std.HashSet.mem_toList.mp hx) y hy)⟩⟩
  obtain ⟨_,paths,_⟩ := reachableFromRoots_exact ran
  let t := Std.HashSet.ofList xs
  have path : ∀ x, x ∈ t ↔ Reach roots (fun v => .ok (next v)) x := by
    intro x
    simpa [t,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList] using paths x
  refine ⟨t,by rw [close,ran]; rfl,fun r hr => (path _).mpr (.root hr),
    fun x hx y hy => (path y).mpr (.step ((path _).mp hx) rfl hy),?_⟩
  intro x mem
  have reach := (path _).mp mem
  clear mem
  induction reach with
  | root here => exact seeds _ here
  | step _ called member ih => cases Except.ok.inj called; exact h _ ih _ member

private theorem covered {xs : List α} (done : close xs next = .ok ps) : Contains ps xs := by
  unfold close at done
  cases ran : reachableFromRoots xs (fun v => .ok (next v)) <;> rw [ran] at done
  · contradiction
  cases done
  intro v hv
  have hit := ((reachableFromRoots_exact ran).2.1 v).mpr (.root hv)
  simpa [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList] using hit

def roots (p : Checked) (n : Notes) (start : Env → List α)
    (site : Env → Notes → CheckedProc → Nat → Instr → List α) :=
  let get := environments p n.plan
  p.procs.flatMap fun q =>
    let g := get.val q.decl
    start g ++ if !body q then [] else
      Analysis.Indexed.flatMapArray q.code fun pc ins =>
        if n.active q.decl.name pc then site g n q pc ins else []

omit [BEq α] [Hashable α] [LawfulBEq α] in
theorem all_roots (test : α → Prop) : (∀ x ∈ roots p n start site, test x) ↔
    ∀ q ∈ p.procs, let g := env p q.decl n.plan
      (∀ x ∈ start g, test x) ∧ ∀ pc ins, body q → n.active q.decl.name pc →
        q.code[pc]? = some ins → ∀ x ∈ site g n q pc ins, test x := by
  simp only [roots,Analysis.Indexed.flatMapArray,(environments p n.plan).property,List.forall_mem_flatMap,List.forall_mem_append]
  apply forall_congr'; intro q
  apply forall_congr'; intro _
  apply and_congr_right; intro _
  cases body q <;> simp
  simp [List.mem_zipIdx_iff_getElem?]
  exact ⟨fun h pc ins on atPC x => h x ins pc atPC on,fun h x ins pc atPC on => h pc ins on atPC x⟩

end

def ActiveWithin (p : Checked) (n m : Notes) :=
  ∀ q ∈ p.procs, ∀ pc < q.code.size, n.active q.decl.name pc → m.active q.decl.name pc

theorem included {α : Type} {start : Env → List α} {site : Env → Notes → CheckedProc → Nat → Instr → List α}
    (on : ActiveWithin p n m) (plan : n.plan = m.plan)
    (localSub : ∀ g q pc ins, site g n q pc ins ⊆ site g m q pc ins) :
    roots p n start site ⊆ roots p m start site := by
  have every := (all_roots (p := p) (n := m) (start := start) (site := site)
    (fun x => x ∈ roots p m start site)).mp (fun _ h => h)
  apply (all_roots (n := n) (start := start) (site := site) (fun x => x ∈ roots p m start site)).mpr
  intro q member
  rw [plan]
  refine ⟨(every q member).1,fun pc ins impl active hit x hx => ?_⟩
  exact (every q member).2 pc ins impl (on q member pc (Array.getElem?_eq_some_iff.mp hit).1 active)
    hit x (localSub _ _ _ _ hx)

def guarded (g : Env) : List Input :=
  let slots := g.caller.args.toArray
  (ScalarInputs.readPositions g.caller).flatMap fun i =>
    if slots[i]?.any (·.ty.isScalar) then [(g.caller.name,i)] else []

theorem guarded_iff : Contains s (guarded g) ↔
    ∀ i ∈ ScalarInputs.readPositions g.caller, ∀ a, g.caller.args[i]? = some a → a.ty.isScalar → (g.caller.name,i) ∈ s := by
  simp only [Contains,guarded,List.getElem?_toArray,List.forall_mem_flatMap]
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  cases g.caller.args[i]? <;> simp

private def repeatAt (_ : Env) (_ : Notes) (_ : CheckedProc) (_ : Nat) := repeated

private def Needed (p : Checked) (n : Notes) (ps : Permissions) (shared : Shared) :=
  Contains ps (roots p n declaredUses needs) ∧ Contains shared (roots p n guarded repeatAt)

private theorem needed (typed : WellTyped p root n) : Needed p n n.permissions n.shared := by
  have step (q) (mem : q ∈ p.procs) (pc : Nat) (ins) (impl : body q)
      (on : n.active q.decl.name pc) (hit : q.code[pc]? = some ins) :
      Permitted (env p q.decl n.plan) n q pc ins := by
    obtain ⟨s,here⟩ := Option.isSome_iff_exists.mp on
    have ok := (typed.atProc q mem).2
    rw [if_pos impl] at ok
    obtain ⟨_,_,actual,may,_⟩ := ok.2.2 pc (Array.getElem?_eq_some_iff.mp hit).1 s here
    cases Option.some.inj (actual.symm.trans hit)
    exact may
  constructor
  · exact (all_roots _).mpr fun q mem => ⟨(typed.atProc q mem).1.2.1,
      fun pc ins yes on hit => (step q mem pc ins yes on hit).2.2⟩
  refine (all_roots _).mpr fun q mem => ⟨guarded_iff.mpr ?_,fun pc ins yes on hit => (step q mem pc ins yes on hit).1⟩
  intro i hi slot atSlot scalar
  obtain ⟨_,other,_,ok⟩ := (typed.atProc q mem).1.2.2.1 i hi
  cases Option.some.inj (other.symm.trans atSlot)
  exact ok scalar

private theorem replace (typed : WellTyped p root n) (all : Needed p n ps shared)
    (perm : Closed p.records ps) (aliases : Retains p n.active shared) :
    WellTyped p root {n with permissions := ps, shared} := by
  refine ⟨typed.entry,typed.procedures,typed.records,typed.fields,typed.preservation,perm,aliases,typed.grants,?_⟩
  intro q mem
  obtain ⟨⟨sig,_,old,other⟩,impl⟩ := typed.atProc q mem
  obtain ⟨uses,permissions⟩ := (all_roots _).mp all.1 q mem
  obtain ⟨args,includeSite⟩ := (all_roots _).mp all.2 q mem
  refine ⟨⟨sig,uses,?_,other⟩,?_⟩
  · intro i hi
    obtain ⟨s,hit,live,_⟩ := old i hi
    exact ⟨s,hit,live,guarded_iff.mp args i hi s hit⟩
  by_cases inside : body q
  · simp only [inside,if_true] at impl ⊢
    refine ⟨impl.1,impl.2.1,?_⟩
    intro pc hi s hit
    obtain ⟨recorded,ins,fetch,may,safe,edges⟩ := impl.2.2 pc hi s hit
    have on : n.active q.decl.name pc := Option.isSome_iff_exists.mpr ⟨s,hit⟩
    exact ⟨recorded,ins,fetch,⟨includeSite pc ins inside on fetch,may.2.1,permissions pc ins inside on fetch⟩,safe,edges⟩
  simpa [inside] using impl

private def children (rs : List Record) (v : Permit) :=
  ((v.1.children rs v.2).getD []).map (v.1,·)

private theorem children_iff (decl : v.1.children rs v.2 = some ts) :
    Contains ps (children rs v) ↔ ∀ t ∈ ts, (v.1,t) ∈ ps := by
  simp only [Contains,children,decl,Option.getD_some,List.forall_mem_map]

private theorem components (valid : Closed rs ps) (uses : Contains ps xs) :
    ∃ cp, close xs (children rs) = .ok cp ∧ Contains cp xs ∧ Closed rs cp ∧ ∀ x ∈ cp, x ∈ ps := by
  have follows : Follows ps (children rs) := by
    intro v hv
    obtain ⟨_,found,more⟩ := valid _ (Std.HashSet.mem_toList.mpr hv)
    exact (children_iff found).mpr more
  obtain ⟨small,ok,all,closed,sub⟩ := minimum uses follows
  refine ⟨small,ok,all,?_,sub⟩
  intro v hv
  have mem := Std.HashSet.mem_toList.mp hv
  obtain ⟨_,found,_⟩ := valid _ (Std.HashSet.mem_toList.mpr (sub _ mem))
  exact ⟨_,found,(children_iff found).mp (closed v mem)⟩

/-- Under the nominal growth law a finite, closed assignment of
    structural permissions can justify these syntactic demands. -/
def Authorizes (rs : List Record) (uses : List Permit) :=
  Nominals.Admitted rs ∧ ∃ ps, Closed rs ps ∧ ∀ u ∈ uses, u ∈ ps

def permits (rs : List Record) (uses : List Permit) : Bool :=
  Nominals.admits rs && (close uses (children rs)).toOption.any (fun ps => decide (Closed rs ps))

theorem permits_iff : permits rs xs ↔ Authorizes rs xs := by
  simp only [permits,Bool.and_eq_true,Nominals.admits_iff,Authorizes]
  constructor
  · rintro ⟨growth,yes⟩
    cases done : close xs (children rs) with
    | error => rw [done] at yes; contradiction
    | ok ps => exact ⟨growth,ps,by simpa [done,Except.toOption] using yes,covered done⟩
  · rintro ⟨growth,ps,closed,uses⟩
    obtain ⟨_,done,_,all,_⟩ := components closed uses
    exact ⟨growth,by simp [done,Except.toOption,all]⟩

instance : Decidable (Authorizes rs xs) := decidable_of_iff _ permits_iff

theorem Authorizes.leaves (growth : Nominals.Admitted rs)
    (allowed : ∀ use ∈ xs, use.1.children rs use.2 = some []) : Authorizes rs xs := by
  have known (v : Permit) : v ∈ Std.HashSet.ofList xs ↔ v ∈ xs := by
    simp [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  refine ⟨growth,_,?_,fun v mem => (known v).mpr mem⟩
  intro v hv
  exact ⟨[],allowed _ ((known _).mp (Std.HashSet.mem_toList.mp hv)),by simp⟩

theorem indexed (p : Checked) (name : String) : p.proceduresByName[name]? = p.findProc? name :=
  p.proceduresByName_eq name

/-- Sharing the lookup and search bound preserves every forwarding query. -/
theorem forwarding_indexed (p : Checked) :
    ScalarInputs.Forwarding.indexed p = ScalarInputs.Forwarding.direct p := by
  unfold ScalarInputs.Forwarding.indexed ScalarInputs.Forwarding.direct
  congr 1
  · exact funext p.proceduresByName_eq
  · apply Thunk.ext
    exact Subtype.ext (p.methods.index _).property

private def edges (active : Nat → Bool) (pc : Nat) : Instr → List (Nat × Input)
  | .step (.call name _ args _) .. => if active pc then args.mapIdx fun j i => (i,(name,j)) else []
  | _ => []

/-- Group each worker's active forwarding edges by the actual slot. -/
private def callIndex (p : Checked) (active : String → Nat → Bool) :=
  p.indexByName fun q => deferredIndex fun _ =>
    Analysis.groupRows (Analysis.Indexed.flatMapArray q.code (edges (active q.decl.name))) id

private def forwarded (calls : Std.HashMap String (Thunk (Std.HashMap Nat (List Input)))) (key : Input) :=
  (calls[key.1]?.bind fun sites => sites.get[key.2]?).getD []

private theorem forwarded_eq (p : Checked) (active key) :
    forwarded (callIndex p active) key = (p.findProc? key.1).toList.flatMap fun q =>
      Analysis.Indexed.flatMapArray q.code fun pc ins => if active key.1 pc then forwards key.2 ins else [] := by
  simp only [forwarded,callIndex,p.indexByName_eq]
  cases hit : p.findProc? key.1
  · rfl
  rename_i q
  rw [Checked.findProc?_eq] at hit
  have same : q.decl.name = key.1 := by simpa using List.find?_some hit
  simp only [Option.map,Option.some_bind,Option.toList,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    deferredIndex,Thunk.get,same,Analysis.Indexed.flatMapArray,Analysis.groupRows_eq,List.map_id,List.filterMap_flatMap]
  congr 1
  funext pair
  obtain ⟨ins,pc⟩ := pair
  unfold edges forwards
  split <;> cases active key.1 pc <;>
    simp_all [Analysis.Indexed.filterMap,List.mapIdx_eq_zipIdx_map,List.filterMap_map,Function.comp_def]

private theorem forwarded_iff {p : Checked} {key : Input} (hit : p.findProc? key.1 = some q) :
    Contains s (forwarded (callIndex p active) key) ↔
      ∀ site ∈ q.code.toList.zipIdx, active key.1 site.2 → Contains s (forwards key.2 site.1) := by
  simp only [Contains,forwarded_eq,Analysis.Indexed.flatMapArray,hit,Option.toList_some,List.forall_mem_flatMap,List.forall_mem_singleton]
  apply forall_congr'; intro here
  apply forall_congr'; intro _
  cases active key.1 here.2 <;> simp

private theorem shared (valid : Retains p active src) (uses : Contains src xs) :
    ∃ s, close xs (forwarded (callIndex p active)) = .ok s ∧ Contains s xs ∧ Retains p active s ∧ ∀ x ∈ s, x ∈ src := by
  have follows : Follows src (forwarded (callIndex p active)) := by
    intro k hk
    obtain ⟨_,hit,_,_,_,keeps⟩ := valid _ (Std.HashSet.mem_toList.mpr hk)
    exact (forwarded_iff hit).mpr fun site hs on => (keeps site hs on).2
  obtain ⟨small,ok,all,closed,sub⟩ := minimum uses follows
  refine ⟨small,ok,all,?_,sub⟩
  intro v hv
  have mem := Std.HashSet.mem_toList.mp hv
  obtain ⟨q,hit,a,actual,localOK,more⟩ := valid _ (Std.HashSet.mem_toList.mpr (sub _ mem))
  exact ⟨q,hit,a,actual,localOK,fun site hs on =>
    ⟨(more site hs on).1,(forwarded_iff hit).mp (closed v mem) site hs on⟩⟩

/-- The required input aliases admit a closed read-only forwarding
    relation over the supplied active sites. -/
def Shares (p : Checked) (active : String → Nat → Bool) (requires_ : List Input) :=
  ∃ inputs, Retains p active inputs ∧ ∀ i ∈ requires_, i ∈ inputs

def shares (p : Checked) (active : String → Nat → Bool) (requires_ : List Input) :=
  (close requires_ (forwarded (callIndex p active))).toOption.any (fun inputs => decide (Retains p active inputs))

theorem shares_iff : shares p active xs ↔ Shares p active xs := by
  unfold shares
  constructor
  · intro yes
    cases done : close xs (forwarded (callIndex p active)) with
    | error => rw [done] at yes; contradiction
    | ok sh => exact ⟨sh,by simpa [done,Except.toOption] using yes,covered done⟩
  rintro ⟨_,ok,all⟩
  obtain ⟨_,done,_,kept,_⟩ := shared ok all
  simp [done,Except.toOption,kept]

instance : Decidable (Shares p active xs) := decidable_of_iff _ shares_iff

def collect (p : Checked) (n : Notes) : Except Failure Notes := do
  let permissions ← close (roots p n declaredUses needs) (children p.records)
  let shared ← close (roots p n guarded repeatAt) (forwarded (callIndex p n.active))
  return {n with permissions,shared}

private def actuals : Instr → List Input
  | .step (.call n _ args _) .. => args.zipIdx.map fun a => (n,a.2)
  | _ => []

private theorem passed (hit : key ∈ forwards i ins) : key ∈ actuals ins := by
  unfold forwards at hit
  split at hit
  · obtain ⟨⟨k,j⟩,mem,got⟩ := List.mem_filterMap.mp hit
    dsimp at got
    split at got
    · cases Option.some.inj got; exact List.mem_map_of_mem mem
    · contradiction
  · contradiction

private theorem bounded_inputs (p : Checked) (active : String → Nat → Bool) (x : Input) :
    forwarded (callIndex p active) x ⊆ p.procs.flatMap (fun q => q.code.toList.flatMap actuals) := by
  rw [forwarded_eq]
  intro y hy
  obtain ⟨q,hq,inside⟩ := List.mem_flatMap.mp hy
  obtain ⟨⟨ins,pc⟩,member,hit⟩ := List.mem_flatMap.mp inside
  dsimp only at hit
  split at hit
  · have here : p.findProc? x.1 = some q := by simpa using hq
    rw [Checked.findProc?_eq] at here
    exact List.mem_flatMap.mpr ⟨q,List.mem_of_find?_eq_some here,
      List.mem_flatMap.mpr ⟨ins,List.fst_mem_of_mem_zipIdx member,passed hit⟩⟩
  · contradiction

/-- Both finite worklists finish even on a graph with missing permissions
    or incompatible aliases. The final typing rules decide those errors. -/
theorem terminates (ok : Nominals.Admitted p.records) (n : Notes) : ∃ more, collect p n = .ok more := by
  obtain ⟨rank,limit,ranked,cap⟩ := ok.ranks
  obtain ⟨allowed,seed,all⟩ := Nominals.finite ranked cap (roots p n declaredUses needs)
  obtain ⟨uses,found⟩ := finishes (next := children p.records) seed (by
    intro k hk u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact all k hk v hv)
  let inputs := roots p n guarded repeatAt
  let links := p.procs.flatMap (fun q => q.code.toList.flatMap actuals)
  obtain ⟨shared,linked⟩ := finishes (roots := inputs) (allowed := inputs ++ links)
    (next := forwarded (callIndex p n.active)) (fun _ h => List.mem_append_left _ h)
    (fun _ _ _ h => List.mem_append_right _ (bounded_inputs p n.active _ h))
  unfold inputs at linked
  exact ⟨{n with permissions := uses,shared},by rw [collect,found,linked]; rfl⟩

theorem complete (typed : WellTyped p root n) :
    ∃ ps sh, collect p {plan := n.plan, frames := n.frames, faulty := n.faulty} =
      .ok {n with permissions := ps, shared := sh, grants := {}} ∧
      WellTyped p root {n with permissions := ps, shared := sh} := by
  have seeds := needed typed
  obtain ⟨ps,found,uses,closed,_⟩ := components typed.permissions seeds.1
  obtain ⟨sh,got,keys,keeps,_⟩ := shared typed.shared seeds.2
  let input : Notes := {plan := n.plan,frames := n.frames,faulty := n.faulty}
  have one : close (roots p input declaredUses needs) (children p.records) = .ok ps := found
  have two : close (roots p input guarded repeatAt) (forwarded (callIndex p input.active)) = .ok sh := got
  refine ⟨ps,sh,?_,replace typed ⟨uses,keys⟩ closed keeps⟩
  change collect p input = _
  rw [collect,one,two]
  rfl

private theorem retained (on : ActiveWithin p n m) (yes : Retains p m.active keys) : Retains p n.active keys := by
  intro key mem
  obtain ⟨q,hit,s,atSlot,keeps,uses⟩ := yes key mem
  refine ⟨q,hit,s,atSlot,keeps,fun site hsite live => uses site hsite ?_⟩
  rw [Checked.findProc?_eq] at hit
  have name : q.decl.name = key.1 := by have := List.find?_some hit; simpa using this
  rw [← name] at live ⊢
  exact on q (List.mem_of_find?_eq_some hit) site.2 (by simpa using List.snd_lt_of_mem_zipIdx hsite) live

theorem least (typed : WellTyped p root m) (on : ActiveWithin p n m) (plan : n.plan = m.plan)
    (uses : ∀ g q pc i, needs g n q pc i ⊆ needs g m q pc i) (ok : collect p n = .ok out) :
    out.faulty = n.faulty ∧ (∀ x ∈ out.permissions, x ∈ m.permissions) ∧ (∀ x ∈ out.shared, x ∈ m.shared) := by
  have seeds := needed typed
  obtain ⟨ps,found,_,_,small⟩ := components (xs := roots p n declaredUses needs) typed.permissions
    (fun x hx => seeds.1 x (included on plan uses hx))
  obtain ⟨sh,got,_,_,sub⟩ := shared (xs := roots p n guarded repeatAt) (retained on typed.shared)
    (fun x hx => seeds.2 x (included on plan (fun _ _ _ _ _ h => h) hx))
  rw [collect,found,got] at ok
  cases Except.ok.inj ok
  exact ⟨rfl,small,sub⟩

end Contracts
end Vive.Core.Typing
