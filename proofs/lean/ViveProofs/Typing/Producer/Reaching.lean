-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Typing.Check
import Vive.Core.Typing.Visits
import Vive.Core.Check.PlaceLoans.Counts
import ViveProofs.Typing.Producer.Definitions

/-! A single-slot reaching-definition query. The flag records a
    property of the last write to a slot. A property preserved by
    the production join holds if every reaching definition has it. -/
namespace ViveProofs.Typing.Producer.Residence
open Vive.Core Vive.Core.Typing
open Vive.Analysis.Reachable

abbrev Key := Nat × Bool

def visited (roots : List Key) (children : Key → Result (List Key)) :=
  (foldFromRoots roots children id (fun _ _ => ()) ()).toOption.map (·.members)

private theorem visited_contains (found : visited roots children = some seen) (path_ : Reach roots children v) :
    seen.contains v := by
  unfold visited at found
  cases walk : foldFromRoots roots children id (fun _ _ => ()) () <;> rw [walk] at found
  · contradiction
  obtain ⟨order,run,eq,_⟩ := foldFromRoots_order walk
  cases Option.some.inj found
  rw [eq]
  exact List.contains_iff_mem.mpr (((reachableFromRoots_exact run).2.1 _).mpr path_)

private theorem visited_replay (found : visited roots children = some seen)
    (same : ∀ x, Reach roots children x → next x = children x) : visited roots next = some seen := by
  unfold visited at found ⊢
  cases ran : foldFromRoots roots children id (fun _ _ => ()) () <;> rw [ran] at found
  · contradiction
  obtain ⟨order,run,eq,_⟩ := foldFromRoots_order ran
  rw [foldFromRoots_replay ran (fun x mem => same x (((reachableFromRoots_exact run).2.1 x).mp
    (by simpa [Std.HashSet.mem_iff_contains,eq] using mem)))]
  exact found

section
variable (prop : SlotState → Bool)

def seed (g : Env) (i : Nat) : List Key := [(0,prop (entry g)[i]!)]

abbrev Destinations := List (Nat × List Nat × List (Nat × SlotState))

def destinations (g : Env) (code : Array Instr) (pc : Nat) : Destinations :=
  match code[pc]? with
  | some (.jump dst) => [(dst,[],[])]
  | some (.step op y n) =>
    (y,rebasing g op,writes g op true) ::
    (if g.caller.mayRefuse g.withoutErr pc op then [(n,rebasing g op,writes g op false)] else []) ++
    (if preflight op then [(n,[],[])] else [])
  | _ => []

def exits (next_ : Nat → Destinations) (i : Nat) (v : Key) : Result (List Key) :=
  .ok ((next_ v.1).map fun (pc,changed,writes) => (pc,mark prop i (v.2 && !changed.contains i) writes))

def edges (g : Env) (code : Array Instr) := exits prop (destinations g code)

private theorem choices {pc : Nat} (hit : code[pc]? = some (.step op y n)) :
    edges prop g code i (pc,b) = .ok ((y,transfer prop g i b op true) ::
      (if g.caller.mayRefuse g.withoutErr pc op then [(n,transfer prop g i b op false)] else []) ++
      (if preflight op then [(n,b)] else [])) := by
  simp only [edges,exits,destinations,hit]
  cases g.caller.mayRefuse g.withoutErr pc op <;> cases preflight op <;> cases b <;> rfl

/-- Every possible path to this instruction ends in a definition
    satisfying the slot predicate. Sparse refusal suppression is conservatively omitted. -/
def every (g : Env) (code : Array Instr) (pc i : Nat) :=
  i < g.slots.size && (visited (seed prop g i) (edges prop g code i)).any fun qs => !qs.contains (pc,false)

private theorem enabled (d : Proc) (can : d.mayRefuse quiet pc op) : op.canTakeFailure := by
  unfold Proc.mayRefuse at can
  split at can <;> first | rfl | assumption

private theorem destination_member {pc : Nat} (hit : code[pc]? = some ins) (mem : item ∈ destinations g code pc) :
    item.1 ∈ Instr.successors ins := by
  simp only [destinations,hit] at mem
  cases ins <;> try contradiction
  case jump =>
    cases List.mem_singleton.mp mem
    exact List.mem_cons_self
  rename_i op y n
  rcases List.mem_append.mp mem with ordinary | prior
  · rcases List.mem_cons.mp ordinary with same | failed
    · cases same
      exact List.mem_cons_self
    split at failed <;> try contradiction
    rename_i can
    cases List.mem_singleton.mp failed
    simp [Instr.successors,Instr.edges,enabled g.caller can]
  split at prior <;> try contradiction
  rename_i yes
  cases List.mem_singleton.mp prior
  exact (preflight_edge (g:=g) (s:=⟨#[],none⟩) (pc:=pc) yes).member

private theorem reachable (p : Reach (seed prop g i) (edges prop g code i) key) : ProcFlow.Visited code key.1 := by
  induction p with
  | root h => cases List.mem_singleton.mp h; exact .entry
  | @step from_ _ _ _ edge move ih =>
    cases Except.ok.inj edge
    obtain ⟨⟨k,rebased,writes⟩,mem,rfl⟩ := List.mem_map.mp move
    cases hit : code[from_.1]?
    · simp [destinations,hit] at mem
    exact ih.edge hit (destination_member hit mem)

private theorem replay (initial : entry g = entry h)
    (choices : ∀ pc, ProcFlow.Visited code pc → destinations g code pc = destinations h code pc)
    (ran : visited (seed prop g i) (edges prop g code i) = some seen) :
    visited (seed prop h i) (edges prop h code i) = some seen := by
  have same : seed prop h i = seed prop g i := by simp only [seed,initial]
  rw [same]
  apply visited_replay ran
  intro x visit
  simp only [edges,exits,choices _ (reachable prop visit)]

/-- Reaching definitions use effects of structurally reachable instructions. -/
theorem every_eq (slots : g.slots = h.slots) (initial : entry g = entry h)
    (choices : ∀ pc, ProcFlow.Visited code pc → destinations g code pc = destinations h code pc) :
    every prop g code = every prop h code := by
  funext pc i
  have same : visited (seed prop g i) (edges prop g code i) = visited (seed prop h i) (edges prop h code i) := by
    cases left : visited (seed prop g i) (edges prop g code i)
    · cases right : visited (seed prop h i) (edges prop h code i)
      · rfl
      have bad := replay prop initial.symm (fun k v => (choices k v).symm) right
      rw [left] at bad
      contradiction
    exact (replay prop initial choices left).symm
  simp only [every,same,slots]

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

variable (prop)

structure Stable (slots : Array Slot) (i : Nat) : Prop where
  inherits : InheritsParents prop
  join_ : ∀ {a b v}, prop a → prop b → Check.Join.choose slots i a b = .ok v → prop v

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
  exact ⟨true,first,fun _ => stable.join_ (old rfl) (new_ rfl) slot⟩

private theorem Status.jump (initial : path prop g code i pc b) (at_ : code[pc]? = some (.jump dst)) :
    path prop g code i dst b :=
  .step initial (show edges prop g code i (pc,b) = .ok [(dst,b)] by simp only [edges,exits,destinations,at_]; cases b <;> rfl) List.mem_cons_self

private theorem Status.advance (initial : path prop g code i pc b)
    (at_ : code[pc]? = some (.step op y n)) (ok : side = false → g.caller.mayRefuse g.withoutErr pc op) :
    path prop g code i (if side then y else n) (transfer prop g i b op side) := by
  refine .step initial (choices prop at_) ?_
  cases side
  · simp [ok rfl]
  exact List.mem_cons_self

private theorem Status.preflight (initial : path prop g code i pc b) (at_ : code[pc]? = some (.step op y n))
    (may_ : preflight op) : path prop g code i n b := by
  have choices := choices (g:=g) (i:=i) (b:=b) prop at_
  simp only [may_,if_true] at choices
  exact .step initial choices (List.mem_append_right _ List.mem_cons_self)

private theorem Status.next (inherited : InheritsParents prop) (width : pt.frame.size = g.slots.size) (bound : i < pt.frame.size)
    (state : Status prop g code i pc pt.frame) (fetch : code[pc]? = some ins)
    (next : Next g pc pt ins k out) :
    Status prop g code i k out.frame := by
  obtain ⟨b,reach,marked⟩ := state
  cases next
  case jump => exact ⟨b,Status.jump reach fetch,marked⟩
  case preflight ws => exact ⟨b,Status.preflight reach fetch (by simp [Typing.preflight,ws]),marked⟩
  case' success =>
    refine ⟨_,Status.advance (side:=true) reach fetch (by simp),?_⟩
  case' refusal may_ =>
    refine ⟨_,Status.advance (side:=false) reach fetch (fun _ => (Bool.and_eq_true_iff.mp may_).1),?_⟩
  all_goals exact transfer_ok inherited width bound marked

end

/-- An issued frame carries the information common to all reaching
    definitions of each of its slots. -/
def Tracked (g : Env) (code : Array Instr) (pc : Nat) (f : Frame) :=
  ∀ (prop : SlotState → Bool) i, i < g.slots.size →
    (∀ slots : Array Slot, slots.size = g.slots.size → Stable prop slots i) → Status prop g code i pc f

theorem Tracked.start : Tracked g code 0 (entry g) :=
  fun _ _ _ _ => ⟨_,.root List.mem_cons_self,id⟩

theorem Tracked.join (left : Tracked g code pc a) (right : Tracked g code pc b)
    (size : slots.size = g.slots.size) (width : a.size = slots.size) (merged : Check.joinLive slots a b = .ok out) :
    Tracked g code pc (out.getD a) := by
  intro prop i hi stable
  exact Status.merge (stable slots size) (size ▸ hi) width (left prop i hi stable) (right prop i hi stable) merged

theorem Tracked.next (seen : Tracked g code pc pt.frame) (width : pt.frame.size = g.slots.size)
    (fetch : code[pc]? = some ins) (edge : Next g pc pt ins k out) : Tracked g code k out.frame := by
  intro prop i hi stable
  exact Status.next (stable g.slots rfl).inherits width (width ▸ hi) (seen prop i hi stable) fetch edge

theorem Tracked.at_site (seen : Tracked g code pc f) (stable : ∀ slots : Array Slot, slots.size = g.slots.size → Stable prop slots i)
    (test : every prop g code pc i) : prop f[i]! := by
  obtain ⟨_,walk,valid⟩ := seen prop i (of_decide_eq_true (Bool.and_eq_true_iff.mp test).1) stable
  exact valid (defined test walk)

theorem Tracked.exactSlot (seen : Tracked g code pc f) (plain : (st matches .partitioned ..) = false)
    (test : every (· == st) g code pc i) : f[i]! = st := by
  apply eq_of_beq
  apply seen.at_site _ test
  intro slots _
  constructor
  · intro v ps r _ _ bad
    rw [←eq_of_beq bad] at plain
    contradiction
  intro a b v x y ok
  rw [eq_of_beq x,eq_of_beq y] at ok
  simp [Check.Join.choose] at ok
  exact beq_iff_eq.mpr ok.symm

def clear (root : Nat) := every (fun s => !s.retains root)

theorem stable_clear (hi : root < slots.size) : Stable (fun s => !s.retains root) slots i := by
  constructor
  · intro v ps r sub before _
    change (!(SlotState.partitioned ps r).retains root) = true
    cases kept : (SlotState.partitioned ps r).retains root <;> try rfl
    have mem := (Check.PlaceLoans.retained _).mp kept
    have old := (Check.PlaceLoans.retained v).mpr (sub mem)
    simp [old] at before
  intro a b v x y ok
  cases read : v.retains root
  · simp [read]
  rcases Check.Join.choose_retains ok hi read with first | second
  · simp [first] at x
  simp [second] at y

theorem Tracked.clear (seen : Tracked g code pc f) (hi : root < g.slots.size) (free : clear root g code pc i) :
    root ∉ f[i]!.parents := by
  have zero := seen.at_site (fun _ width => stable_clear (width ▸ hi)) free
  intro held
  rw [(Check.PlaceLoans.retained _).mpr held] at zero
  contradiction

end ViveProofs.Typing.Producer.Residence
