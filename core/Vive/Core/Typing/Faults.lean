-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Dependents.Closure
import Vive.Core.Typing.Contracts

namespace Vive.Core.Typing.Faults

abbrev Set := Std.HashSet String
private abbrev Cause := String × Option String

private def start (g : Env) : List Cause :=
  (if g.caller.nativeFault then [(g.caller.name,none)] else []) ++
    g.caller.callback.toList.map (fun cb => (g.caller.name,some cb.1))

private def site (g : Env) (_ : Notes) (_ : CheckedProc) (_ : Nat) (ins : Instr) : List Cause :=
  match ins with
  | .step (.call name ..) .. => [(g.caller.name,some name)]
  | _ => if (ins.faultArgsWith (fun _ _ => false)).isSome then [(g.caller.name,none)] else []

private def Implies (s : Set) (edge : Cause) : Prop := edge.2.all s.contains → edge.1 ∈ s

private theorem initial : (∀ e ∈ start g, Implies s e) ↔
    (g.caller.nativeFault → g.caller.name ∈ s) ∧
    ∀ cb ∈ g.caller.callback.toList, cb.1 ∈ s → g.caller.name ∈ s := by
  simp only [start,List.forall_mem_append,List.forall_mem_map,Implies]
  cases g.caller.nativeFault <;> simp [Std.HashSet.mem_iff_contains]

private theorem instruction : (∀ e ∈ site g n q pc ins, Implies s e) ↔
    ((ins.faultArgsWith (fun name _ => s.contains name)).isSome → g.caller.name ∈ s) := by
  have local_ (hit : Bool) :
      (∀ e ∈ if hit then [(g.caller.name,none)] else [], Implies s e) ↔ (hit → g.caller.name ∈ s) := by
    cases hit <;> simp [Implies]
  specialize local_ (ins.faultArgsWith (fun _ _ => false)).isSome
  cases ins
  case' step op _ _ => cases op
  case step.call => dsimp only [site,Instr.faultArgsWith]; simp [Implies]
  all_goals exact local_

private def seeds (xs : List Cause) := xs.filterMap fun (n,d) => if d.isNone then some n else none
private def edges (xs : List Cause) := xs.filterMap fun (n,d) => d.map (n,·)

private theorem implies_iff : (∀ e ∈ xs, Implies s e) ↔
    (∀ n ∈ seeds xs, n ∈ s) ∧ ∀ a b, (a,b) ∈ edges xs → b ∈ s → a ∈ s := by
  simp [seeds,edges,Implies,List.mem_filterMap,Std.HashSet.mem_iff_contains]
  constructor
  · intro ok
    exact ⟨fun _ _ _ h a b => by cases a; cases b; exact ok _ _ h rfl,
      fun _ _ _ _ h a b => by cases a; cases b; exact ok _ _ h⟩
  · rintro ⟨roots,follow⟩ name (_|target) mem on
    · exact roots _ _ _ mem rfl rfl
    exact follow _ _ _ _ mem rfl rfl on

private def Closed (p : Checked) (n : Notes) (s : Set) :=
  ∀ e ∈ Contracts.roots p n start site, Implies s e

private def Subset (a b : Set) := ∀ n ∈ a, n ∈ b

private def solve (causes : List Cause) : Except Failure Set :=
  ((dependents (edges causes) (seeds causes)).mapError (Certification.Failure.mk "" none)).map Std.HashSet.ofList

def collect (p : Checked) (n : Notes) := solve (Contracts.roots p n start site)

private theorem smallest (h : ∀ e ∈ cs, Implies faults e) :
    ∃ s, solve cs = .ok s ∧ (∀ e ∈ cs, Implies s e) ∧ Subset s faults := by
  obtain ⟨sources,follows⟩ := implies_iff.mp h
  obtain ⟨xs,done,sub⟩ := dependents_least (allowed := faults.toList)
    (fun _ h => Std.HashSet.mem_toList.mpr (sources _ h))
    (fun a b edge hb => Std.HashSet.mem_toList.mpr (follows a b edge (Std.HashSet.mem_toList.mp hb)))
  let s := Std.HashSet.ofList xs
  have incl : ∀ x, x ∈ s ↔ x ∈ xs := by
    intro x
    simp [s,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  refine ⟨s,by simp only [solve,done]; rfl,implies_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact fun x seed => (incl x).mpr ((dependents_closed done).1 seed)
  · exact fun a b edge mem => (incl a).mpr ((dependents_closed done).2 a b edge ((incl b).mp mem))
  · exact fun x hx => Std.HashSet.mem_toList.mp (sub ((incl x).mp hx))

private theorem least (h : Closed p n faults) :
    ∃ s, collect p n = .ok s ∧ Closed p n s ∧ Subset s faults := smallest h

private theorem solution (cs : List Cause) : ∃ s, solve cs = .ok s ∧ ∀ e ∈ cs, Implies s e := by
  let callers := Std.HashSet.ofList (cs.map Prod.fst)
  have all : ∀ e ∈ cs, Implies callers e := by
    intro e he _
    simpa [callers,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList] using List.mem_map_of_mem (f:=Prod.fst) he
  obtain ⟨s,ok,closed,_⟩ := smallest all
  exact ⟨s,ok,closed⟩

theorem terminates (p : Checked) (n : Notes) : ∃ s, collect p n = .ok s := by
  obtain ⟨s,ok,_⟩ := solution (Contracts.roots p n start site)
  exact ⟨s,ok⟩

/-- The annotation propagates faults only through instructions active
    in the supplied frame table, including the native and callback boundaries. -/
structure Policy (p : Checked) (n : Notes) (s : Set) : Prop where
  native : ∀ q ∈ p.procs, q.decl.nativeFault → q.decl.name ∈ s
  callback : ∀ q ∈ p.procs, ∀ cb ∈ q.decl.callback.toList, cb.1 ∈ s → q.decl.name ∈ s
  event : ∀ q ∈ p.procs, ∀ pc ins, body q → n.active q.decl.name pc → q.code[pc]? = some ins →
    (ins.faultArgsWith (fun name _ => s.contains name)).isSome → q.decl.name ∈ s

private theorem policy_iff : Closed p n s ↔ Policy p n s := by
  simp only [Closed,Contracts.all_roots,initial,instruction]
  constructor
  · exact fun h => ⟨fun q m => (h q m).1.1,fun q m => (h q m).1.2,fun q m => (h q m).2⟩
  · exact fun h q m => ⟨⟨h.native q m,h.callback q m⟩,h.event q m⟩

theorem collected (ok : collect p n = .ok faults) :
    Policy p n faults ∧ ∀ s, Policy p n s → ∀ k ∈ faults, k ∈ s := by
  obtain ⟨_,read_,closed⟩ := solution (Contracts.roots p n start site)
  cases Except.ok.inj (ok.symm.trans read_)
  refine ⟨policy_iff.mp closed,fun s h => ?_⟩
  obtain ⟨_,result,_,incl⟩ := least (policy_iff.mpr h)
  cases Except.ok.inj (result.symm.trans ok)
  exact incl

private def causes (p : Checked) := p.procs.flatMap fun q =>
  let g := env p q.decl {}
  start g ++ q.code.toList.flatMap (site g {} q 0)

/-- A bound computed from every instruction, independent of the
    inferred flow frames and their active sites. -/
def potential (p : Checked) := (solve (causes p)).toOption.getD {}

structure Covers (s : Set) (q : CheckedProc) : Prop where
  native : q.decl.nativeFault → q.decl.name ∈ s
  callback : ∀ cb ∈ q.decl.callback.toList, cb.1 ∈ s → q.decl.name ∈ s
  events : ∀ ins ∈ q.code.toList, (ins.faultArgsWith (fun name _ => s.contains name)).isSome → q.decl.name ∈ s

private theorem covers_iff : (∀ e ∈ causes p, Implies s e) ↔ ∀ q ∈ p.procs, Covers s q := by
  simp only [causes,List.forall_mem_flatMap,List.forall_mem_append,initial,instruction]
  constructor
  · intro all q mem
    obtain ⟨⟨native,callback⟩,events⟩ := all q mem
    exact ⟨native,callback,events⟩
  intro all q mem
  have ok := all q mem
  exact ⟨⟨ok.native,ok.callback⟩,ok.events⟩

theorem potential_covers (p : Checked) : ∀ q ∈ p.procs, Covers (potential p) q := by
  obtain ⟨s,ok,all⟩ := solution (causes p)
  rw [potential,ok]
  exact covers_iff.mp all

theorem potential_least (valid : ∀ q ∈ p.procs, Covers s q) : ∀ n ∈ potential p, n ∈ s := by
  obtain ⟨_,ok,_,sub⟩ := smallest (covers_iff.mpr valid)
  rw [potential,ok]
  exact sub

private theorem faults_of_typed (typed : WellTyped p root n) : Closed p n n.faulty := by
  refine (Contracts.all_roots _).mpr fun q hq => ?_
  obtain ⟨⟨_,_,_,leaf,callback⟩,sites⟩ := typed.atProc q hq
  refine ⟨initial.mpr ⟨leaf,?_⟩,fun pc ins impl active hit => instruction.mpr ?_⟩
  · intro key mem
    obtain ⟨_,_,_,call⟩ := callback _ mem
    exact call
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp active
  rw [if_pos impl] at sites
  obtain ⟨_,_,fetch,permit,_⟩ := sites.2.2 pc (Array.getElem?_eq_some_iff.mp hit).1 _ hs
  cases Option.some.inj (hit.symm.trans fetch)
  exact permit.2.1

/-- Blocking more calls preserves the actuals transferred by every
    instruction that already faulted. -/
private theorem transfer_mono {ins : Instr} {first next : String → List Ty → Bool}
    (sub : ∀ name ts, first name ts → next name ts)
    (args : ins.faultArgsWith first = some xs) : ins.faultArgsWith next = some xs := by
  cases ins
  case' step op _ _ => cases op
  case step.call _ _ name ts _ _ =>
    dsimp only [Instr.faultArgsWith] at args ⊢
    split at args <;> try contradiction
    rw [if_pos (sub name ts (by assumption))]
    exact args
  all_goals exact args

private theorem fewer_args {ins : Instr} (sub : Subset src dst)
    (args : ins.faultArgsWith (fun name _ => src.contains name) = some xs) :
    ins.faultArgsWith (fun name _ => dst.contains name) = some xs :=
  transfer_mono (fun name _ yes => Std.HashSet.mem_iff_contains.mp (sub name (Std.HashSet.mem_iff_contains.mpr yes))) args

private theorem fewer_needs (sub : Subset src n.faulty) :
    needs g {n with faulty := src} q pc ins ⊆ needs g n q pc ins := by
  dsimp only [needs]
  cases opts : ins.faultArgsWith (fun name _ => src.contains name) with
  | none => cases ins.faultArgsWith (fun name _ => n.faulty.contains name) <;> simp
  | some xs => simp [fewer_args sub opts]

private theorem fewer_grants (sub : Subset src dst) (ok : Authorized p q pc held dst g ins) :
    Authorized p q pc held src g ins := by
  cases ins
  case' step op _ _ => cases op
  case step.call =>
    obtain ⟨target,found,split,valid,frame,guard_,more⟩ := ok
    exact ⟨target,found,split,valid,frame,fun h => guard_ (sub _ h),more⟩
  all_goals exact ok

theorem narrower_grants (sub : ∀ x ∈ src, x ∈ dst) (valid : Protocols p q held dst) : Protocols p q held src := by
  obtain ⟨leaf,entry,sites⟩ := valid
  refine ⟨leaf,entry,fun pc hi s hs => ?_⟩
  obtain ⟨_,hit,allowed⟩ := sites _ hi _ hs
  exact ⟨_,hit,fewer_grants sub allowed⟩

private theorem replace (typed : WellTyped p root n) (closed : Closed p n faults)
    (sub : Subset faults n.faulty) : WellTyped p root {n with faulty := faults} := by
  refine ⟨typed.entry,typed.procedures,typed.records,typed.fields,typed.preservation,
    typed.permissions,typed.shared,?_,?_⟩
  · exact fun used q mem => narrower_grants sub (typed.grants used q mem)
  intro q mem
  obtain ⟨⟨sig,uses,ro,_,cb⟩,sites⟩ := typed.atProc q mem
  obtain ⟨head,next⟩ := (Contracts.all_roots _).mp closed q mem
  obtain ⟨leaf,callback⟩ := initial.mp head
  refine ⟨⟨sig,uses,ro,leaf,?_⟩,?_⟩
  · intro c hc
    obtain ⟨_,hit,arity,_⟩ := cb _ hc
    exact ⟨_,hit,arity,callback _ hc⟩
  by_cases inside : body q
  · simp only [inside,if_true] at sites ⊢
    refine ⟨sites.1,sites.2.1,fun pc hi s point => ?_⟩
    obtain ⟨recorded,ins,fetch,may,safe,steps⟩ := sites.2.2 pc hi s point
    have on : n.active q.decl.name pc := Option.isSome_iff_exists.mpr ⟨s,point⟩
    exact ⟨recorded,ins,fetch,⟨may.1,instruction.mp (next pc ins inside on fetch),
      fun t h => may.2.2 t (fewer_needs sub h)⟩,safe,steps⟩
  simpa [inside] using sites

theorem complete (typed : WellTyped p root n) :
    ∃ faults, collect p {plan := n.plan,frames := n.frames} = .ok faults ∧
      WellTyped p root {n with faulty := faults} := by
  obtain ⟨s,ran,closed,sub⟩ := least (faults_of_typed typed)
  exact ⟨s,ran,replace typed closed sub⟩

theorem minimal (typed : WellTyped p root m) (on : Contracts.ActiveWithin p n m)
    (plan : n.plan = m.plan) (run : collect p n = .ok faults) :
    (∀ name ∈ faults, name ∈ m.faulty) ∧
      ∀ g q pc ins, needs g {n with faulty := faults} q pc ins ⊆ needs g m q pc ins := by
  have closes : Closed p n m.faulty := fun e he =>
    faults_of_typed typed e (Contracts.included on plan (fun _ _ _ _ _ h => h) he)
  obtain ⟨_,hit,_,sub⟩ := least closes
  cases Except.ok.inj (hit.symm.trans run)
  exact ⟨sub,fun _ _ _ _ => fewer_needs sub⟩

end Vive.Core.Typing.Faults
