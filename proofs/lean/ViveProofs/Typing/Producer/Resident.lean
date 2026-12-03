-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Scopes

/-! A single-slot reaching-definition query. The flag records a
    property of the last write to a slot. A property preserved by
    the production join holds if every reaching definition has it. -/
namespace ViveProofs.Typing.Producer.Residence
open Vive.Core Vive.Core.Typing
open Vive.Analysis.Reachable

abbrev Key := Nat × Bool

def visited (roots : List Key) (children : Key → Result (List Key)) :=
  (foldFromRoots roots id children (fun _ _ => ()) ()).toOption.map (·.members)

private theorem visited_contains (found : visited roots children = some seen) (path_ : Reach roots children v) :
    seen.contains v := by
  unfold visited at found
  cases walk : foldFromRoots roots id children (fun _ _ => ()) () <;> rw [walk] at found
  · contradiction
  obtain ⟨order,run,eq,_⟩ := foldFromRoots_order walk
  cases Option.some.inj found
  rw [eq]
  exact List.contains_iff_mem.mpr (((reachableFromRoots_exact run).2.1 _).mpr path_)

section
variable (prop : SlotState → Bool)

def mark (i : Nat) (flag : Bool) (writes : List (Nat × SlotState)) :=
  writes.foldl (fun prev (j,st) => if i = j then prop st else prev) flag

def effect (g : Env) (i : Nat) (flag : Bool) (op : Op) (success : Bool) := mark prop i flag (updates g #[] op success)

def seed (g : Env) (i : Nat) : List Key := [(0,prop (entry g)[i]!)]

abbrev Destinations := List (Nat × List (Nat × SlotState))

def destinations (g : Env) (code : Array Instr) (pc : Nat) : Destinations :=
  match code[pc]? with
  | some (.jump dst) => [(dst,[])]
  | some (.step op y n) =>
    (y,updates g #[] op true) ::
    (if g.caller.mayRefuse g.withoutErr pc op then [(n,updates g #[] op false)] else []) ++
    (if preflight op then [(n,[])] else [])
  | _ => []

def exits (next_ : Nat → Destinations) (i : Nat) (v : Key) : Result (List Key) :=
  .ok ((next_ v.1).map fun (pc,writes) => (pc,mark prop i v.2 writes))

def edges (g : Env) (code : Array Instr) := exits prop (destinations g code)

private theorem choices {pc : Nat} (hit : code[pc]? = some (.step op y n)) :
    edges prop g code i (pc,b) = .ok ((y,effect prop g i b op true) ::
      (if g.caller.mayRefuse g.withoutErr pc op then [(n,effect prop g i b op false)] else []) ++
      (if preflight op then [(n,b)] else [])) := by
  simp only [edges,exits,destinations,hit]
  cases g.caller.mayRefuse g.withoutErr pc op <;> cases preflight op <;> rfl

/-- Every possible path to this instruction ends in a definition
    satisfying the slot predicate. Sparse refusal suppression is conservatively omitted. -/
def every (g : Env) (code : Array Instr) (pc i : Nat) :=
  i < g.slots.size && (visited (seed prop g i) (edges prop g code i)).any fun qs => !qs.contains (pc,false)

private def path (g : Env) (code : Array Instr) (i pc : Nat) (flag : Bool) :=
  Reach (seed prop g i) (edges prop g code i) (pc,flag)

variable {prop}

private theorem defined (h : every prop g code pc i) (exists_ : path prop g code i pc b) : b := by
  simp only [every,Bool.and_eq_true] at h
  cases eq : visited (seed prop g i) (edges prop g code i)
  · rw [eq] at h
    exact Bool.noConfusion h.2
  cases b <;> try rfl
  have mem := visited_contains eq exists_
  simp [eq,mem] at h

private theorem flag_ok (writes : List (Nat × SlotState)) (hi : i < f.size) (valid : b = true → prop f[i]! = true)
    (new_ : mark prop i b writes) : prop (applyChanges f writes)[i]! = true := by
  induction writes generalizing f b with
  | nil => exact valid new_
  | cons pair ws ih =>
    obtain ⟨j,st⟩ := pair
    let updated := f.setIfInBounds j st
    have bound : i < updated.size := by simpa [updated] using hi
    change prop (applyChanges updated ws)[i]! = true
    change mark prop i (if i = j then prop st else b) ws = true at new_
    refine ih bound ?_ new_
    intro ok
    have slot := Check.Flow.set_cell f j i st
    change updated[i]! = _ at slot
    rw [slot]
    by_cases here : i = j
    · subst j
      simpa [hi] using ok
    simp [Ne.symm here,valid (by simpa [here] using ok)]

private theorem unplaced (flat : NoPlaces g) (i : Nat) : (g.slot i).placeHome = none := by
  unfold Env.slot
  by_cases hi : i < g.slots.size
  · have no := Array.any_eq_false.mp flat i hi
    simpa [hi] using no
  rw [getElem?_neg g.slots i hi]; rfl

private theorem no_partition (flat : NoPlaces g) : retainedPartition g op = none := by
  unfold retainedPartition
  split <;> try rfl
  rename_i dst args
  have no : partitioned g (.unpack dst args) = false := by
    cases args
    · rfl
    rename_i v vs
    simp [partitioned,Check.partition,unplaced flat v]
  simp [no,guard,Bind.bind,Option.bind]

theorem writes_eq (flat : NoPlaces g) (ordinary : op ≠ .bank .cleanup) : updates g f op b = updates g #[] op b := by
  unfold updates
  split <;> try rfl
  · exact (ordinary rfl).elim
  simp only [takeState,no_partition flat]

variable (prop)

def Stable (slots : Array Slot) (i : Nat) :=
  ∀ {a b v}, prop a → prop b → Check.Join.choose slots i a b = .ok v → prop v

private def Status (g : Env) (code : Array Instr) (i pc : Nat) (s : Frame) :=
  ∃ b, path prop g code i pc b ∧ (b = true → prop s[i]! = true)

variable {prop}

private theorem Status.merge (stable : Stable prop slots i) (hi : i < slots.size) (size : a.size = slots.size)
    (left : Status prop g code i pc a) (right : Status prop g code i pc b)
    (merged : Check.joinLive slots a b = .ok out) : Status prop g code i pc (out.getD a) := by
  obtain ⟨x,first,old⟩ := left
  obtain ⟨y,second,new_⟩ := right
  cases x
  · exact ⟨false,first,Bool.noConfusion⟩
  cases y
  · exact ⟨false,second,Bool.noConfusion⟩
  have slot := (Check.joinLive_selected size merged).2.2 i hi
  exact ⟨true,first,fun _ => stable (old rfl) (new_ rfl) slot⟩

private theorem Status.jump (initial : path prop g code i pc b) (at_ : code[pc]? = some (.jump dst)) :
    path prop g code i dst b :=
  .step initial (show edges prop g code i (pc,b) = .ok [(dst,b)] by simp only [edges,exits,destinations,at_]; rfl) List.mem_cons_self

private theorem Status.advance (initial : path prop g code i pc b)
    (at_ : code[pc]? = some (.step op y n)) (ok : side = false → g.caller.mayRefuse g.withoutErr pc op) :
    path prop g code i (if side then y else n) (effect prop g i b op side) := by
  refine .step initial (choices prop at_) ?_
  cases side
  · simp [ok rfl]
  exact List.mem_cons_self

private theorem Status.preflight (initial : path prop g code i pc b) (at_ : code[pc]? = some (.step op y n))
    (may_ : preflight op) : path prop g code i n b := by
  have choices := choices (g:=g) (i:=i) (b:=b) prop at_
  simp only [may_,if_true] at choices
  exact .step initial choices (List.mem_append_right _ List.mem_cons_self)

private theorem Status.next (valid : LinkedBody q) (flat : NoPlaces (env p q.decl plan)) (bound : i < pt.frame.size)
    (state : Status prop (env p q.decl plan) q.code i pc pt.frame) (fetch : q.code[pc]? = some ins)
    (next : Next (env p q.decl plan) pc pt ins k out) :
    Status prop (env p q.decl plan) q.code i k out.frame := by
  obtain ⟨b,reach,marked⟩ := state
  cases next
  case jump => exact ⟨b,Status.jump reach fetch,marked⟩
  case preflight ws => exact ⟨b,Status.preflight reach fetch (by simp [Typing.preflight,ws]),marked⟩
  case' success =>
    refine ⟨_,Status.advance (side:=true) reach fetch (by simp),?_⟩
  case' refusal may_ =>
    refine ⟨_,Status.advance (side:=false) reach fetch (fun _ => (Bool.and_eq_true_iff.mp may_).1),?_⟩
  all_goals
    obtain ⟨ordinary,retire_⟩ := valid.ordinary (p:=p) (plan:=plan) (f:=pt.frame) fetch
    simp only [Typing.advance,retire_,result,writes_eq flat ordinary]
    exact flag_ok _ bound marked

theorem at_site (stable : Stable prop c.slots i) (ok : FormedBody p q plan) (flat : NoPlaces (env p q.decl plan)) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : every prop (env p q.decl plan) q.code pc i) : prop row.live[i]! := by
  let g := env p q.decl plan
  have bound : i < g.slots.size := of_decide_eq_true (Bool.and_eq_true_iff.mp ready).1
  have hi : i < c.slots.size := (sent.aligned (p:=p) (plan:=plan)).width ▸ bound
  have valid : Preserved g c.slots q.code values (Status prop g q.code i) := by
    constructor
    · exact ⟨_,.root List.mem_cons_self,id⟩
    · exact fun left _ => Status.merge stable hi left.1
    intro pc pt ins width _ old fetch k out next
    exact Status.next ok.1 flat (width ▸ bound) old fetch next
  obtain ⟨_,walk,held⟩ := ((ok.closedWith sent links facts valid).1 _ _ active).2
  exact held (defined ready walk)

end

def live := every (· == .live)
def clear (root : Nat) := every (fun s => !s.retains root)

private theorem stable_live (slots : Array Slot) (i : Nat) : Stable (· == .live) slots i := by
  intro a b v x y ok
  rw [eq_of_beq x,eq_of_beq y] at ok
  exact beq_iff_eq.mpr (Except.ok.inj ok).symm

theorem resident (ok : FormedBody p q plan) (flat : NoPlaces (env p q.decl plan)) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : live (env p q.decl plan) q.code pc i) : row.live[i]! = .live :=
  eq_of_beq (at_site (stable_live _ _) ok flat sent links facts active ready)

private theorem stable_clear (hi : root < slots.size) : Stable (fun s => !s.retains root) slots i := by
  intro a b v x y ok
  cases read : v.retains root
  · simp [read]
  rcases Check.Join.choose_retains ok hi read with first | second
  · simp [first] at x
  simp [second] at y

def unlocked (g : Env) (code : Array Instr) (pc root : Nat) :=
  root < g.slots.size && (List.range g.slots.size).all fun i => !(g.ty i).isExclusiveView || clear root g code pc i

def Unlocked (g : Env) (s : Frame) (root : Nat) := ∀ h ∈ s.toList.zipIdx, (g.ty h.2).isExclusiveView → root ∉ h.1.parents

theorem unheld (ok : FormedBody p q plan) (flat : NoPlaces (env p q.decl plan)) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : unlocked (env p q.decl plan) q.code pc root) :
    Unlocked (env p q.decl plan) row.live root := by
  rintro ⟨v,i⟩ mem unique parent
  have found : row.live[i]? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨hi,here⟩ := Array.getElem?_eq_some_iff.mp found
  have bound := ((ok.closed sent links facts).1 pc row active).width
  simp only [unlocked,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ready
  have root_ := (sent.aligned (p:=p) (plan:=plan)).width ▸ ready.1
  have free := ready.2 i (bound ▸ hi)
  simp only [unique,Bool.not_true,Bool.false_or] at free
  have clear_ := at_site (stable_clear root_) ok flat sent links facts active free
  have held := (Check.PlaceLoans.retained _).mpr parent
  rw [getElem!_pos row.live i hi,here] at clear_
  simp only [held,Bool.not_true] at clear_
  contradiction

/-- A pop writes to a vacant destination. Check whether any
    non-forgettable slot can still retain that destination. -/
def unclaimed (g : Env) (code : Array Instr) (pc root : Nat) :=
  root < g.slots.size && (List.range g.slots.size).all fun i => (g.slot i).canForget || clear root g code pc i

theorem available (ok : FormedBody p q plan) (flat : NoPlaces (env p q.decl plan)) (sent : Issued q c t)
    (links : Links p q c) (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (ready : unclaimed (env p q.decl plan) q.code pc root) :
    Check.Flow.AccessFacts.Free row.live root := by
  let g := env p q.decl plan
  have formed := ((ok.closed sent links facts).1 pc row active).2.2
  simp only [unclaimed,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ready
  have root_ := (sent.aligned (p:=p) (plan:=plan)).width ▸ ready.1
  apply Array.any_eq_false.mpr
  intro i hi bad
  have bound : i < g.slots.size := formed.1 ▸ hi
  rcases Bool.or_eq_true_iff.mp (ready.2 i bound) with can | free
  · have same : g.slots[i]! = g.slot i := by simp [Env.slot,bound,getElem!_pos g.slots i bound]
    have no := ((formed.2 _ bound).forget (same ▸ can)).2
    rw [getElem!_pos row.live i hi] at no
    have mem := (Check.PlaceLoans.retained _).mp bad
    simp [no] at mem
  have clear_ := at_site (stable_clear root_) ok flat sent links facts active free
  rw [getElem!_pos row.live i hi] at clear_
  simp [bad] at clear_

end ViveProofs.Typing.Producer.Residence


