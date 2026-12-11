-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Analysis.Reachable
import Vive.ControlFlow.ReachProof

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

private theorem pointIndex_inj (x y : Nat × Bool) (h : pointIndex x = pointIndex y) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  cases a <;> cases b <;> simp [pointIndex] at h ⊢ <;> omega

private theorem pointIndex_bound (x : Nat × Bool) (ok : intact code exit x) :
    pointIndex x < 2 * code.size := by
  by_cases bound : x.1 < code.size
  · unfold pointIndex
    cases x.2 <;> simp <;> omega
  · simp [intact,Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at ok

theorem checks_iff : checks lookup s k ↔ Preserves lookup s k := by
  cases h : lookup k.1 with
  | none => simp [Preserves,checks,h]
  | some code =>
    simp only [checks,h,Option.any_some]
    rw [ControlFlow.allIndexed_iff pointIndex_inj pointIndex_bound]
    constructor
    · intro valid
      exact ⟨code,h,fun i b seen => valid _ seen⟩
    · rintro ⟨other,got,valid⟩ ⟨i,b⟩ seen
      cases Option.some.inj (h.symm.trans got)
      exact valid _ _ seen

/-- Transferring a claim depends only on its edges and exit predicates. -/
theorem checks_congr (before : src k.1 = some a) (after : dst k.1 = some b)
    (step : edges a s k.2.1 = edges b s k.2.1) (same : intact a k.2.2 = intact b k.2.2) :
    checks src s k = checks dst s k := by
  apply Bool.eq_iff_iff.mpr
  simp [checks_iff,Preserves,before,after,Path,step,same]

theorem bodies_eq (p : Checked) (n : String) :
    bodies p n = (p.findProc? n).bind (fun q => body? p.methods q.decl q.code) := by
  simp only [bodies,bodies.lookup,Thunk.get,Checked.proceduresByName_eq,bind]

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
  unfold forwards forwardsWith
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


end Vive.Core.CallFrame
