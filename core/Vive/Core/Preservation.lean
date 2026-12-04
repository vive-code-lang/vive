-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame

namespace Vive.Core.CallFrame
open Analysis.Reachable

/-- Finite paths through the calls and both ordinary exits of one body. -/
abbrev Path (code : Array Instr) (s : Plan) (i : Nat) := Reach [(0,true)] (edges code s i)

theorem paths_finite (code : Array Instr) (s : Plan) (i : Nat) :
    ∃ xs, reachableFromRoots [(0,true)] (edges code s i) = .ok xs := by
  let points := (List.range code.size).flatMap fun pc =>
    advance code s i pc true ++ advance code s i pc false
  apply admits_iff_finite_solution.mpr
  refine ⟨(0,true)::points,by simp,?_⟩
  rintro ⟨pc,b⟩ _
  refine ⟨advance code s i pc b,rfl,?_⟩
  intro j found
  have bound : pc < code.size := by
    by_cases in_ : pc < code.size
    · exact in_
    simp [advance,Array.getElem?_eq_none (by omega : code.size ≤ pc)] at found
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨pc,List.mem_range.mpr bound,?_⟩
  cases b <;> simp [found]

/-- Preservation concerns all syntactic paths to this exit, including
    loop backedges. An unavailable body supplies no preservation claim. -/
def Preserves (lookup : Bodies) (s : Plan) (k : Claim) : Prop :=
  ∃ code, lookup k.1 = some code ∧
    ∀ pc held, Path code s k.2.1 (pc,held) → intact code k.2.2 (pc,held)

theorem checks_iff : checks lookup s k ↔ Preserves lookup s k := by
  cases h : lookup k.1 with
  | none => simp [Preserves,checks,h]
  | some code =>
    obtain ⟨xs,ran⟩ := paths_finite code s k.2.1
    have exact_ := (reachableFromRoots_exact ran).2.1
    simp only [checks,h,Option.any_some,ran,Except.toOption,List.all_eq_true]
    constructor
    · intro valid
      exact ⟨code,h,fun i b seen => valid _ ((exact_ _).mpr seen)⟩
    · rintro ⟨other,got,valid⟩ ⟨i,b⟩ mem
      cases Option.some.inj (h.symm.trans got)
      exact valid _ _ ((exact_ _).mp mem)

theorem bodies_eq (p : Checked) (n : String) :
    bodies p n = (p.findProc? n).bind (fun q => body? p.methods q.decl q.code) := by
  have lookup (xs : List CheckedProc) :
      (xs.foldr (fun q (m : Std.HashMap String CheckedProc) => m.insert q.decl.name q) {})[n]? =
        xs.find? (·.decl.name == n) := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
      cases (q.decl.name == n) <;> simp [ih]
  simp only [bodies,bodies.lookup,Thunk.get,Checked.proceduresByName,lookup,Checked.findProc?_eq,bind]

theorem bodies_none (found : p.procs.find? (·.decl.name == n) = some q)
    (native : q.decl.nativeLeaf.isSome) : bodies p n = none := by
  simp [bodies_eq,Checked.findProc?_eq,found,body?,native]

theorem body_of {p : Checked} (found : bodies p n = some code) :
    ∃ q, p.procs.find? (·.decl.name == n) = some q ∧ q.code = code := by
  rw [bodies_eq,Checked.findProc?_eq] at found
  cases q : p.procs.find? (·.decl.name == n) with
  | none => simp [q] at found
  | some proc =>
    simp only [q,bind,Option.bind,body?] at found
    split at found
    · contradiction
    · exact ⟨proc,rfl,Option.some.inj found⟩

theorem forwards_iff : (name,j) ∈ forwards code f ↔ ∃ ts args ws y n i,
    (.step (.call name ts args ws) y n : Instr) ∈ code.toList ∧ (i,j) ∈ args.zipIdx ∧ f i := by
  unfold forwards
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨ins,site,use⟩
    split at use
    · obtain ⟨⟨i,r⟩,pair,eq⟩ := List.mem_filterMap.mp use
      dsimp at eq
      split at eq
      · cases Option.some.inj eq
        exact ⟨_,_,_,_,_,_,site,pair,by assumption⟩
      · contradiction
    · contradiction
  · rintro ⟨ts,args,ws,y,n,i,site,pair,yes⟩
    exact ⟨_,site,List.mem_filterMap.mpr ⟨(i,j),pair,by simp [yes]⟩⟩

/-- Every fresh demand is a named argument at an actual call site. This
    bounds discovery even for a forged graph or a recursive SCC. -/
theorem discoverable (lookup : Bodies) (roots : List Formal) (rows : List (Array Instr))
    (owned : ∀ name code, lookup name = some code → code ∈ rows) :
    ∃ found, discovery lookup roots = .ok found := by
  let vertices := rows.flatMap fun code => forwards code (fun _ => true)
  apply admits_iff_finite_solution.mpr
  refine ⟨roots ++ vertices,fun _ h => List.mem_append_left _ h,?_⟩
  intro key _
  refine ⟨_,rfl,?_⟩
  rintro ⟨name,j⟩ h
  unfold children at h
  cases code : lookup key.1 with
  | none => simp [code] at h
  | some c =>
    simp only [code,Option.elim_some] at h
    obtain ⟨_,_,_,_,_,_,site,pair,_⟩ := forwards_iff.mp h
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨c,owned _ _ code,
      forwards_iff.mpr ⟨_,_,_,_,_,_,site,pair,rfl⟩⟩

theorem discovered (p : Checked) (roots : List Formal) : ∃ found, discovery (bodies p) roots = .ok found := by
  apply discoverable _ _ (p.procs.map CheckedProc.code)
  intro name code hit
  obtain ⟨q,place,rfl⟩ := body_of hit
  exact List.mem_map_of_mem (List.mem_of_find?_eq_some place)

/-- Only forwarded inputs on a route out of this procedure can affect
    the rule. A stronger set of callee facts can only retain more values. -/
def Extends (scope : List Formal) (s t : Plan) : Prop :=
  ∀ k, formal k ∈ scope → k ∈ s → k ∈ t

private theorem more_kept {code : Array Instr} {pc : Nat} (has : Extends (forwards code (· == i)) s t)
    (site : code[pc]? = some (.step op y n)) (retained : keeps s i side op = true) :
    keeps t i side op = true := by
  cases op <;> try exact retained
  case call label ts args ws =>
    apply List.all_eq_true.mpr
    rintro ⟨k,j⟩ operand
    have held := List.all_eq_true.mp retained (k,j) operand
    change (k != i || (t.contains (label,j,side) && !ws.any (·.position == j))) = true
    by_cases same : k = i
    · subst k
      have use : formal (label,j,side) ∈ forwards code (· == i) := by
        apply forwards_iff.mpr
        have codeMem : (.step (.call label ts args ws) y n : Instr) ∈ code.toList :=
          List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using site)
        exact ⟨_,_,_,_,_,i,codeMem,operand,by simp⟩
      have ⟨present,plain⟩ : (label,j,side) ∈ s ∧ ws.any (·.position == j) = false := by simpa using held
      simpa using And.intro (has _ use present) plain
    · simp [same]

theorem edge (atPC : code[pc]? = some (.step op yes no)) (legal : ok = true ∨ canRefuse op) :
    ((if ok then yes else no),held && keeps plan i ok op) ∈ advance code plan i pc held := by
  cases ok <;> simp_all [advance]

theorem step_edge (atPC : code[pc]? = some (.step op yes no)) (passed : v ∈ advance code plan i pc held) :
    ∃ ok, (ok = true ∨ canRefuse op) ∧ v = ((if ok then yes else no),held && keeps plan i ok op) := by
  simp only [advance,atPC,List.mem_cons] at passed
  rcases passed with eq | no
  · exact ⟨true,.inl rfl,eq⟩
  split at no <;> try contradiction
  exact ⟨false,.inr (by assumption),List.mem_singleton.mp no⟩

private theorem parallel_path (more : Extends (forwards code (· == i)) s t)
    (visit : Path code t i a) :
    ∃ held, Path code s i (a.1,held) ∧ (held = true → a.2 = true) := by
  induction visit with
  | root member =>
    cases List.mem_singleton.mp member
    exact ⟨true,.root List.mem_cons_self,id⟩
  | @step here _ target prev search mem ih =>
    obtain ⟨before,prior,cmp⟩ := ih
    cases Except.ok.inj search
    cases hit : code[here.1]? with
    | none => simp [advance,hit] at mem
    | some instr =>
      cases instr with
      | jump dst =>
        simp only [advance,hit,List.mem_singleton] at mem
        subst target
        exact ⟨before,.step prior rfl (by simp [advance,hit]),cmp⟩
      | fault | ret _ => simp [advance,hit] at mem
      | step op y n =>
        obtain ⟨ok,legal,rfl⟩ := step_edge hit mem
        refine ⟨before && keeps s i ok op,.step prior rfl (edge hit legal),?_⟩
        simp only [Bool.and_eq_true]
        exact fun kept => ⟨cmp kept.1,more_kept more hit kept.2⟩

theorem extends_check (h : checks lookup s k = true) (incl : Extends (children lookup (formal k)) s t) :
    checks lookup t k = true := by
  obtain ⟨code,hit,ok⟩ := checks_iff.mp h
  refine checks_iff.mpr ⟨code,hit,?_⟩
  intro pc held path
  simp only [children,formal,hit,Option.elim_some] at incl
  obtain ⟨b,seen,stay⟩ := parallel_path incl path
  have good := ok _ _ seen
  unfold intact at *
  split at good
  · rename_i _ exit eq
    simp only [eq,Bool.or_eq_true]
    exact (Bool.or_eq_true_iff.mp good).imp_right stay
  · simp_all
  · contradiction


private theorem solve_greatest (good : closed lookup a)
    (domain : ∀ i ∈ scope, children lookup i ⊆ scope) (initial : Extends scope a plan) :
    Extends scope a (solve lookup back plan todo queued) := by
  have remove {q : Plan} {k : Claim} (contains : Extends scope a q) (bad : checks lookup q k = false) :
      Extends scope a (q.erase k) := by
    intro c site has
    have ne : c ≠ k := by
      intro eq
      subst c
      have ok := List.all_eq_true.mp good _ (Std.HashSet.mem_toList.mpr has)
      have current := extends_check ok (fun k' use mem => contains k' (domain _ site use) mem)
      rw [bad] at current
      contradiction
    simpa [ne,Ne.symm ne] using contains c site has
  fun_induction solve lookup back plan todo queued
  · rename_i found
    rw [solve,found]
    exact initial
  · rename_i found ih
    rw [solve,found]
    exact ih (remove initial (by simpa using List.find?_some found))
  · rename_i bad rest ih
    rw [solve,dif_pos bad]
    exact ih (remove initial bad.2)
  · rename_i h ih
    rw [solve,dif_neg h]
    exact ih initial

/-- A formal is demanded at a site or by forwarding a demanded formal. -/
abbrev Demanded (lookup : Bodies) (needs : List Formal) := Reach needs fun k => .ok (children lookup k)

abbrev Requested (p : Checked) := Demanded (bodies p) (p.procs.flatMap fun q => demands q.code)

private theorem nonempty_roots (h : Demanded lookup needs f) : needs.isEmpty = false := by
  induction h with
  | root mem => cases needs <;> simp_all
  | step _ _ _ ih => exact ih

private theorem solve_subset : k ∈ solve lookup back plan todo queued → k ∈ plan := by
  fun_induction solve lookup back plan todo queued
  · rename_i h
    rw [solve,h]; exact id
  · rename_i h ih
    rw [solve,h]; exact fun m => (Std.HashSet.mem_erase.mp (ih m)).2
  · rename_i h _ ih
    rw [solve,dif_pos h]; exact fun m => (Std.HashSet.mem_erase.mp (ih m)).2
  · rename_i h ih
    rw [solve,dif_neg h]; exact ih

/-- No successful claim can arise outside the discovered forwarding graph. -/
theorem inferFrom_reached (hit : k ∈ inferFrom lookup needs) : Demanded lookup needs (formal k) := by
  unfold inferFrom at hit
  split at hit
  · simp at hit
  have found := solve_subset hit
  simp only [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem] at found
  obtain ⟨i,mem,out⟩ := List.mem_flatMap.mp found
  cases d : discovery lookup needs with
  | error _ => simp [d,Except.toOption] at mem
  | ok xs =>
    simp only [d,Except.toOption,Option.getD_some] at mem
    have asked := ((reachableFromRoots_exact d).2.1 i).mp mem
    rcases (by simpa [exits] using out : k = (i.1,i.2,true) ∨ k = (i.1,i.2,false)) with rfl|rfl <;> exact asked

theorem inferFrom_greatest_reached (discovery_ : discovery lookup needs = .ok work) (asked : Demanded lookup needs (formal k))
    (valid : closed lookup plan) (contains : k ∈ plan) : k ∈ inferFrom lookup needs := by
  obtain ⟨_,exact_,more⟩ := reachableFromRoots_exact discovery_
  have nonempty := nonempty_roots asked
  have initial : Extends work plan (Std.HashSet.ofList (work.flatMap exits)) := by
    rintro ⟨name,i,side⟩ needed _
    simp only [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap]
    exact ⟨(name,i),needed,by cases side <;> simp [exits]⟩
  have closed_ : ∀ f ∈ work, children lookup f ⊆ work := by
    intro f h
    obtain ⟨_,ok,subs⟩ := more _ h
    cases Except.ok.inj ok
    exact subs
  simp only [inferFrom,nonempty,Bool.false_eq_true,↓reduceIte,discovery_,Except.toOption,Option.getD_some]
  exact solve_greatest valid closed_ initial _ ((exact_ _).mpr asked) contains

theorem inferFrom_greatest (discovery_ : discovery lookup needs = .ok work) (asked : formal k ∈ needs)
    (valid : closed lookup plan) (contains : k ∈ plan) : k ∈ inferFrom lookup needs :=
  inferFrom_greatest_reached discovery_ (.root asked) valid contains

theorem inferFrom_full : k ∈ inferFrom (bodies p) needs ↔ Demanded (bodies p) needs (formal k) ∧
    ∃ plan, validates p plan ∧ k ∈ plan := by
  constructor
  · exact fun hit => ⟨inferFrom_reached hit,_,inferredFrom_valid _ _,hit⟩
  rintro ⟨reached,_,ok,mem⟩
  obtain ⟨_,done⟩ := discovered p needs
  exact inferFrom_greatest_reached done reached ok mem

theorem infer_full : k ∈ infer p ↔ Requested p (formal k) ∧ ∃ plan, validates p plan ∧ k ∈ plan :=
  inferFrom_full

/-- A promise survives the worklist exactly when *some* closed set of
    preservation facts establishes it. This includes mutually recursive
    forwarding; there is no iteration or call-depth bound. -/
theorem inferFrom_iff (asked : formal k ∈ needs) :
    k ∈ inferFrom (bodies p) needs ↔ ∃ plan, validates p plan ∧ k ∈ plan := by
  rw [inferFrom_full]
  exact and_iff_right (.root asked)

theorem infer_iff (site : q ∈ p.procs) (needed : formal k ∈ demands q.code) :
    k ∈ infer p ↔ ∃ plan, validates p plan ∧ k ∈ plan :=
  inferFrom_iff (List.mem_flatMap.mpr ⟨q,site,needed⟩)

end Vive.Core.CallFrame
