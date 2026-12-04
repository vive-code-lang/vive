-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Operands
import ViveProofs.Typing.Producer.Promises
import Vive.Core.Typing.Positions.Calls

/-! The preservation analysis follows sparse tables and compact cursors.
    A type parameter can receive one through a generic call. A renamed
    boolean, reference or index operand is disjoint from such a formal. -/
namespace ViveProofs.Typing.Producer.Tables
open Vive.Core Vive.Core.Typing
variable {g : Env} {r : ReadMap}

def carrier : Ty → Bool
  | .slots _ | .compact _ | .var _ => true
  | _ => false

private theorem elsewhere (here : carrier (g.ty i)) (ty : ReadMap.Preserves g.slots f) (other : carrier (g.ty (f j)) = false) :
    j ≠ i ∧ f j ≠ i := by
  have old := other
  rw [Vive.Core.Typing.Allocation.view ty] at old
  constructor <;> intro eq <;> subst i <;> simp_all

private theorem noncarrier (h : t matches Ty.ref _) : carrier t = false := by
  split at h <;> first | rfl | contradiction

private theorem lender (ok : Ty.lendsOctets t s) : carrier t = false := by
  unfold Ty.lendsOctets at ok
  split at ok <;> first | rfl | contradiction

private theorem element_lender (h : Ty.elementLoan? t formal rs = some (n,elem)) : carrier t = false := by
  have source := (Ty.elementLoan_spec h).1
  cases n
  case place =>
    have shape := ((Ty.wholeView_iff ..).mp (Ty.elementLoan_place h).2.2.1).1
    cases t <;> first | rfl | contradiction
  all_goals cases t <;> first | rfl | contradiction

private theorem same (here : carrier (g.ty i)) (ty : ReadMap.Preserves g.slots f) (other : carrier (g.ty (f j)) = false) :
    (j != i) = (f j != i) := by
  obtain ⟨a,b⟩ := elsewhere here ty other
  rw [bne_iff_ne.mpr a,bne_iff_ne.mpr b]

private theorem pair {a b d : Nat} (x : a ≠ i ∧ e ≠ i) (y : b ≠ i ∧ f ≠ i) :
    (![a,b,d].contains i) = (![e,f,d].contains i) := by
  simp [Ne.symm x.1,Ne.symm x.2,Ne.symm y.1,Ne.symm y.2]

private theorem full (h : Check.OperandScope.Resolved g op) (renamed : ¬stable op) : HasOperands g op := by
  rcases h with ok | deferred
  · exact ok
  unfold Check.OperandScope.Deferred at deferred
  split at deferred <;> contradiction

theorem primitive_keeps (here : carrier (g.ty i)) (ty : r.Typed g.slots) (known : Qualified g (r.operation op))
    (prim : primitive op) : CallFrame.keeps src i side op = CallFrame.keeps dst i side (r.operation op) := by
  by_cases old : stable op
  · exact keeps_eq r op old
  have t := full known.resolved (by rwa [stable_eq])
  unfold stable at old
  split at old <;> try contradiction
  · rename_i a b
    have h : g.ty (r.slot a) = .boolean ∧ g.ty (r.slot b) = .boolean := t.1
    change ((true && a != i) && b != i) = ((true && r.slot a != i) && r.slot b != i)
    rw [same here ty.places (j := a) (by rw [h.1]; rfl),same here ty.places (j := b) (by rw [h.2]; rfl)]
  · rename_i v s
    have h : (g.ty (r.slot s)).lendsOctets (g.ty (r.slot v)) := t.1.1
    obtain ⟨x,y⟩ := elsewhere here ty.places (lender h)
    change (![s].contains i) = (![r.slot s].contains i)
    simp [Ne.symm x,Ne.symm y]
  · rename_i s v n elem
    have h : (g.ty (r.slot s)).elementLoan? (g.ty (r.slot v)) g.records = some (n,elem) := t.1.1
    obtain ⟨x,y⟩ := elsewhere here ty.places (element_lender h)
    change (![s].contains i) = (![r.slot s].contains i)
    simp [Ne.symm x,Ne.symm y]
  · rename_i f d a b
    have h : (g.ty (r.slot a) matches .ref _) ∧ g.ty (r.slot a) = g.ty (r.slot b) := t.1.2
    change (![a,b,d].contains i) = (![r.slot a,r.slot b,d].contains i)
    apply pair (elsewhere here ty.places (noncarrier h.1))
    apply elsewhere here ty.places
    rw [←h.2]
    exact noncarrier h.1
  · rename_i a j f e
    cases j
    · rfl
    rename_i k
    have w := (t.2.2 (r.word k) (by exact List.mem_cons_self ..)).2
    have word : g.ty (r.word k) = .word := w.resolve_left (by intro h; contradiction)
    obtain ⟨x,y⟩ := elsewhere here ty.words (j := k) (by rw [word]; rfl)
    change (((true && a != i) && !(i == k)) && e != i) = (((true && a != i) && !(i == r.word k)) && e != i)
    rw [beq_eq_false_iff_ne.mpr (Ne.symm x),beq_eq_false_iff_ne.mpr (Ne.symm y)]
  · rename_i d a
    have h : g.ty (r.slot a) matches .ref _ := t.1.2
    change ((true && d != i) && a != i) = ((true && d != i) && r.slot a != i)
    rw [same here ty.places (noncarrier h)]

theorem keeps (here : carrier (g.ty i)) (ty : r.Typed g.slots) (known : Qualified g (r.operation op)) :
    CallFrame.keeps plan i side op = CallFrame.keeps plan i side (r.operation op) := by
  by_cases prim : primitive op
  · exact primitive_keeps here ty known prim
  unfold primitive at prim
  split at prim <;> try contradiction
  rw [Allocation.map_call]
  simp [CallFrame.keeps,Function.comp_def]

inductive Marker : Instr → Nat → Prop
  | table : Marker (.step (.sinit i (.lit a)) y n) i
  | cursor : Marker (.step (.compactKeep i j) y n) i

private theorem noted {slots : Std.HashSet Nat} :
    i ∈ CallFrame.track slots ins ↔ i ∈ slots ∨ Marker ins i := by
  constructor
  · intro mem
    unfold CallFrame.track at mem
    split at mem <;> try exact .inl mem
    all_goals rcases Std.HashSet.mem_insert.mp mem with eq | mem <;> try exact .inl mem
    all_goals cases beq_iff_eq.mp eq <;> first | exact .inr .table | exact .inr .cursor
  rintro (mem | marker)
  · unfold CallFrame.track; split <;> simp [mem]
  cases marker <;> simp [CallFrame.track]

private theorem markers (lines : List Instr) (slots : Std.HashSet Nat) :
    i ∈ lines.foldl CallFrame.track slots ↔ i ∈ slots ∨ ∃ ins ∈ lines, Marker ins i := by
  induction lines generalizing slots with
  | nil => simp
  | cons ins lines ih => simp [ih,noted,or_assoc]

def Tracked (code : Array Instr) (i : Nat) := i ∈ CallFrame.tracked code

theorem tracked_iff : Tracked code i ↔ ∃ ins ∈ code.toList, Marker ins i := by
  simpa [Tracked,CallFrame.tracked] using markers code.toList {} (i := i)

theorem initialized (hit : (code : Array Instr)[(pc : Nat)]? = some (.step (.sinit i (.lit a)) y n)) : Tracked code i :=
  tracked_iff.mpr ⟨_,Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit),.table⟩

private theorem at_line (known : ResolvedCode g code) (mem : (.step op y n : Instr) ∈ code.toList) : Qualified g op := by
  obtain ⟨pc,hi,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  exact known (Array.getElem?_eq_some_iff.mpr ⟨hi,eq⟩)

theorem sparse_of_seeds (known : ResolvedCode (env p d plan) code) (any_ : code.any VacantSuffix.seeds) : Sparse d := by
  obtain ⟨ins,mem,seed⟩ := Array.any_eq_true.mp any_
  unfold VacantSuffix.seeds at seed
  split at seed <;> try contradiction
  rename_i i n y z eq
  rcases (known (Array.getElem?_eq_some_iff.mpr ⟨mem,eq⟩)).resolved with typed | deferred
  · have h : ((env p d plan).ty i matches .slots _) := typed.1
    have hi : i < d.slots.length := typed.2.1 (.write,i) (by exact List.mem_cons_self ..)
    apply List.any_eq_true.mpr
    rw [Env.ty,slot_eq,getElem!_pos d.slots i hi] at h
    exact ⟨d.slots[i],List.getElem_mem _,h⟩
  contradiction

theorem tracked_type (known : ResolvedCode g code) (has : Tracked code i) : carrier (g.ty i) := by
  obtain ⟨_,member,mark⟩ := tracked_iff.mp has
  cases mark
  · rcases (at_line known member).resolved with typed | deferred
    · have slot : (g.ty i matches .slots _) := typed.1
      split at slot <;> simp_all [carrier]
    contradiction
  rename_i j y n
  rcases (at_line known member).resolved with typed | deferred
  · change carrier (g.ty i)
    rw [show g.ty i = .compact (g.ty j) from typed.1]; rfl
  contradiction

private theorem before (has : carrier (Ty.subst t bs)) : carrier t := by
  cases t <;> first | rfl | simp [Ty.subst,carrier] at has

private theorem parameter (app : Application g d ts args ws) (arg : (i,s) ∈ args.zip d.args)
    (actual : carrier (g.ty i)) : carrier s.ty := by
  rcases app.member arg with eq | other
  · rw [eq] at actual
    exact before actual
  rcases Ty.sharedView_cases other with ⟨eq,_⟩ | ⟨_,eq,_⟩ <;> rw [eq] at actual <;> contradiction

def Named (p : Checked) (k : CallFrame.Formal) :=
  ∃ q, p.findProc? k.1 = some q ∧ carrier ((env p q.decl {}).ty k.2)

private theorem forwarded (known : ResolvedCode (env p d plan) code) (input : ∀ i, wanted i = true → carrier ((env p d plan).ty i))
    (mem : k ∈ CallFrame.forwards code wanted) : Named p k := by
  obtain ⟨name,j⟩ := k
  obtain ⟨ts,args,ws,y,n,i,site,actual,have_⟩ := CallFrame.forwards_iff.mp mem
  obtain ⟨callee,lookup,app⟩ := (full (at_line known site).resolved (by simp [stable])).1
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some.mp lookup
  obtain ⟨a,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp actual)
  have b : j < q.decl.args.length := app.2.1 ▸ a
  have pair : (i,q.decl.args[j]) ∈ args.zip q.decl.args := by
    refine List.mem_iff_getElem.mpr ⟨j,by simp only [List.length_zip,app.2.1,Nat.min_self]; exact b,?_⟩
    simp [eq]
  have yes := parameter app pair (input i have_)
  refine ⟨q,found,?_⟩
  simpa [Env.ty,slot_eq,Proc.slots,getElem!_def,List.getElem?_append_left b,b] using yes

variable {o : Admission.Origin}

private theorem lookup_mem (found : (p : Checked).findProc? n = some q) : q ∈ p.procs := by
  rw [Checked.findProc?_eq] at found
  exact List.mem_of_find?_eq_some found

theorem requested (ok : o.Produces src concrete exclude p) (req : CallFrame.Requested p k) : Named p k := by
  have known {q : CheckedProc} (mem : q ∈ p.procs) : ResolvedCode (env p q.decl {}) q.code :=
    fun site => produced_operator ok mem site
  induction req with
  | root member =>
    obtain ⟨q,mem,demand⟩ := List.mem_flatMap.mp member
    unfold CallFrame.demands at demand
    dsimp only at demand
    split at demand
    · contradiction
    exact forwarded (known mem) (fun _ h => tracked_type (known mem) (Std.HashSet.mem_iff_contains.mpr h)) demand
  | @step parent _ _ prev called next ih =>
    cases called
    unfold CallFrame.children at next
    cases eq : CallFrame.bodies p parent.1 <;> simp [eq] at next
    rename_i code
    obtain ⟨proc,named,rfl⟩ := CallFrame.body_of eq
    obtain ⟨q,found,yes⟩ := ih
    rw [Checked.findProc?_eq,named] at found
    cases found
    exact forwarded (known (List.mem_of_find?_eq_some named)) (fun _ h => by rwa [beq_iff_eq.mp h]) next

theorem requested_type (ok : o.Produces src concrete exclude p) (req : CallFrame.Requested p k)
    (lookup : p.findProc? k.1 = some q) : carrier ((env p q.decl plan).ty k.2) := by
  obtain ⟨_,found,yes⟩ := requested ok req
  cases Option.some.inj (found.symm.trans lookup)
  exact yes

end ViveProofs.Typing.Producer.Tables
