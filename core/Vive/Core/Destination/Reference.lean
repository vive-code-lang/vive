-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination.History
import Vive.Core.Reference.Machine

namespace Vive.Core.Destination
open Reference

def ticketIndex (s : Slots) (slot : Nat) : Option Nat :=
  match s[slot]?.join with
  | some (.word n) => some n.toNat
  | _ => none

/-- Observe a fill from the worker's input operands. -/
def publication (s : Slots) : DestinationOp Nat Arg → Option (Nat × Value)
  | .fill _ ticket item => do return (← ticketIndex s ticket, ← s[item]?.join)
  | _ => none

inductive Site (s : Slots) (view ticket : Nat) : DestinationOp Nat Arg → Prop where
  | claim (room : s[ticket]? = some none) : Site s view ticket (.claim ticket view arg)
  | fill : Site s view ticket (.fill view ticket item)
  | cancel : Site s view ticket (.cancel view ticket)

private theorem live (h : liveAt s i = .ok v) : s[i]?.join = some v := by
  unfold liveAt at h
  split at h
  · cases h; assumption
  · cases h

private theorem operand (h : readArg s (.reg i) = .ok v) : ticketIndex s i = some v.toNat := by
  obtain ⟨_, got, read⟩ := Result.bind_ok h
  split at read
  · cases read
    rw [ticketIndex,live got]
  · cases read

def Holds (s : Slots) (ticket : Nat) (held : Bool) : Prop :=
  if held then ∃ i, s[ticket]? = some (some (.word i)) else s[ticket]? = some none

def issued (ok : Bool) : DestinationOp Nat Arg → Bool
  | .claim .. => ok
  | _ => false

private theorem bound_of_word (h : readArg s (.reg i) = .ok v) : i < s.size := by
  have read := operand h
  by_cases inside : i < s.size
  · exact inside
  · rw [ticketIndex,Array.getElem?_eq_none (Nat.le_of_not_gt inside)] at read
    cases read

variable {cells : Array (Cell Value)} {m : Memory} {id : Nat}

private theorem lookup (present : m.arenas[id]? = some cells) : m.arenas[id]! = cells := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,present]
  rfl

/-- Project the real instruction, including refusal, to a cell and ticket
    update. Neither settlement instruction tests membership at run time. -/
theorem projects (site : Site s view ticket op)
    (origin : liveAt s view = .ok (.reference (.opaque "destinations" id)))
    (present : m.arenas[id]? = some cells)
    (executed : runOp policy s m (.destination op) = .ok out) :
    ∃ next, out.mem.arenas[id]? = some next ∧
      Change cells (ticketIndex s ticket) next (ticketIndex out.slots ticket) (publication s op) ∧
      Holds out.slots ticket (issued out.ok op) ∧
      ∀ peer : Nat, id ≠ peer → out.mem.arenas[peer]? = m.arenas[peer]? := by
  have others (values : Array (Cell Value)) (peer : Nat) (away : id ≠ peer) :
      (m.arenas.insert id values)[peer]? = m.arenas[peer]? := by
    simp [Std.HashMap.getElem?_insert,away]
  cases site
  case' claim room => skip
  case' fill item => skip
  all_goals
    obtain ⟨root,fromView,rest⟩ := Result.bind_ok executed <;>
    obtain ⟨_,read,matchRoot⟩ := Result.bind_ok fromView <;>
    rw [origin] at read <;> cases Except.ok.inj read <;> cases matchRoot <;>
    obtain ⟨i,read,rest⟩ := Result.bind_ok rest
  case claim =>
    have bound := (Array.getElem?_eq_some_iff.mp room).1
    have fresh : ticketIndex s ticket = none := by simp [ticketIndex,room]
    cases hit : claim? cells i.toNat with
    | none =>
      simp only [lookup present,hit,pure,Except.pure, Except.ok.injEq] at rest
      subst out
      exact ⟨_,present,by simpa [fresh,publication] using Change.refused (cells := cells),room,by simp⟩
    | some held =>
      simp only [lookup present,hit,pure,Except.pure, Except.ok.injEq] at rest
      subst out
      refine ⟨held, Std.HashMap.getElem?_insert_self,?_,⟨i,by simp [bound]⟩,others _⟩
      have next : ticketIndex (s.set! ticket (some (.word i))) ticket = some i.toNat := by
        simp [ticketIndex,Array.set!_eq_setIfInBounds,bound]
      simpa only [fresh,next,publication] using Change.issue hit
  case fill =>
    obtain ⟨value,got,rest⟩ := Result.bind_ok rest
    simp only [lookup present,pure,Except.pure, Except.ok.injEq] at rest
    subst out
    have bound := bound_of_word read
    have empty : ((s.set! ticket none).set! item none)[ticket]? = some none := by
      by_cases eq : item = ticket <;> simp [Array.getElem?_setIfInBounds,eq,bound]
    refine ⟨_, Std.HashMap.getElem?_insert_self,?_,empty,others _⟩
    have clear : ticketIndex ((s.set! ticket none).set! item none) ticket = none := by
      rw [ticketIndex,empty]; rfl
    simpa only [publication, operand read, live got,clear,Option.map_some,Option.bind_some,bind,pure] using
      Change.settle (cells := cells) (i := i.toNat) (some value)
  case cancel =>
    simp only [lookup present,pure,Except.pure, Except.ok.injEq] at rest
    subst out
    have empty : (s.set! ticket none)[ticket]? = some none := by simp [bound_of_word read]
    refine ⟨_, Std.HashMap.getElem?_insert_self,?_,empty,others _⟩
    have clear : ticketIndex (s.set! ticket none) ticket = none := by rw [ticketIndex,empty]; rfl
    simpa only [operand read,clear,publication,Option.map] using
      Change.settle (cells := cells) (i := i.toNat) none

/-- At an arena instruction the small-step interpreter performs exactly
    the operation projected above and selects its actual success/refusal edge. -/
theorem machine_step (instruction : f.proc.code[f.pc]? = some (.step (.destination op) yes no))
    (ran : Machine.advance program policy f stack m = .ok next) :
    ∃ out, runOp policy f.slots m (.destination op) = .ok out ∧
      next = .next {f with pc := if out.ok then yes else no, slots := out.slots} stack out.mem := by
  simp only [Machine.advance,instruction] at ran
  obtain ⟨out,raw,done⟩ := Result.bind_ok ran
  exact ⟨out,raw,(Except.ok.inj done).symm⟩

/-- A projection to one arena. Different workers may act in any order.
    Passing a ticket between frames may change its physical register. The
    next instruction reads the last result for that logical ticket place.
    The trace records the actual fill operands, newest first. -/
inductive Run (id : Nat) (initial : Array (Cell Value)) (before : Tickets) :
    List Nat → List (Nat × Value) → Array (Cell Value) → Tickets → Prop where
  | start : Run id initial before [] [] initial before
  | step {m : Memory} {cells : Array (Cell Value)} (prior : Run id initial before actors fills cells t)
      (site : Site s view ticket op)
      (origin : liveAt s view = .ok (.reference (.opaque "destinations" id)))
      (input : m.arenas[id]? = some cells)
      (active : ticketIndex s ticket = t who)
      (ran : runOp policy s m (.destination op) = .ok out)
      (output : out.mem.arenas[id]? = some next) :
      Run id initial before (who :: actors) ((publication s op).toList ++ fills) next
        (assign t who (ticketIndex out.slots ticket))

def Residents (initial cells : Array (Cell Value)) (fills : List (Nat × Value)) : Prop :=
  ∀ (i : Nat) (v : Value), cells[i]? = some (.filled v) ↔ (i,v) ∈ fills ∨ initial[i]? = some (.filled v)

/-- Every live ticket names a distinct reserved cell. Interleaved claims,
    including a retry after cancellation, cannot overwrite a filled cell. -/
theorem Run.sound (run : Run id initial before actors fills cells t) (inv : Covers initial before) :
    Covers cells t ∧ cells.size = initial.size ∧ Residents initial cells fills ∧
    (fills.map Prod.fst).Nodup ∧ cells.countP occupied = initial.countP occupied + fills.length := by
  induction run with
  | start => exact ⟨inv, rfl, by simp [Residents], by simp⟩
  | @step actors fills t s view ticket op who policy out next m cells
      prior site origin input active ran output ih =>
    obtain ⟨_,hit,change,_⟩ := projects site origin input ran
    cases Option.some.inj (hit.symm.trans output)
    rw [active] at change
    obtain ⟨covers,length,residents,unique,count⟩ := ih
    obtain ⟨covers',length'⟩ := covers.advance change
    refine ⟨covers',length'.trans length,?_,?_,?_⟩
    · intro i v
      rw [(covers.publications (j := i) (v := v) change).1, residents i v]
      simp [or_assoc]
    · cases add : publication s op with
      | none => simpa using unique
      | some pair =>
        obtain ⟨i,v⟩ := pair
        have held := covers.held ((covers.publications change).2 add)
        have fresh : i ∉ fills.map Prod.fst := by
          intro bad
          obtain ⟨⟨j,w⟩,old,rfl⟩ := List.mem_map.mp bad
          have filled := (residents j w).mpr (.inl old)
          rw [held] at filled
          cases filled
        simpa using List.nodup_cons.mpr ⟨fresh,unique⟩
    · rw [covers.count change, count, List.length_append]
      omega

theorem Run.untouched (run : Run id initial before actors fills cells t) (away : w ∉ actors) :
    t w = before w := by
  induction run with
  | start => rfl
  | step _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons,not_or] at away
    simp [assign,away.1,ih away.2]

/-- Until the holder acts, no other claimant can acquire its position. -/
theorem Run.in_flight (run : Run id initial before actors fills cells t)
    (inv : Covers initial before) (away : w ∉ actors) (owned : before w = some i) :
    t w = some i ∧ cells[i]? = some .reserved ∧ claim? cells i = none := by
  have retained := (run.untouched away).trans owned
  have held := (run.sound inv).1.held retained
  exact ⟨retained,held,by simp [claim?,held]⟩

/-- Successful preparation establishes the initial empty correspondence. -/
theorem prepared (bound : owner < s.size)
    (executed : runOp policy s m (.destination (.prepare owner size)) = .ok out)
    (ok : out.ok = true) :
    ∃ (i : Nat) (n : UInt64), readArg s size = .ok n ∧
      out.slots[owner]? = some (some (.opaque "destinations" i)) ∧
      out.mem.arenas[i]? = some (Array.replicate n.toNat .vacant) := by
  obtain ⟨n,read,rest⟩ := Result.bind_ok executed
  dsimp only at rest
  split at rest <;> rename_i h
  all_goals try { cases rest; cases ok }
  cases Except.ok.inj rest
  exact ⟨_,n,read,by simp [bound],Std.HashMap.getElem?_insert_self⟩

private theorem finish_item (cells : Array (Cell Value)) (i : Nat) (v : Value) :
    (Destination.finish cells)[i]? = some (some v) ↔ cells[i]? = some (.filled v) := by
  rw [Destination.finish,Array.getElem?_map]
  cases cells[i]? with
  | none => simp
  | some cell => cases cell <;> simp

/-- Recovery returns exactly the publications. The worker return theorem
    supplies the empty ticket set independently of the loan checker. -/
def Recovered (id dst n : Nat) (fills : List (Nat × Value)) (cells : Array (Cell Value)) (out : Effect) :=
    (∀ i : Nat, cells[i]? ≠ some .reserved) ∧ (fills.map Prod.fst).Nodup ∧
    out.ok = true ∧ out.mem.arenas[id]? = none ∧
    ∃ xs : Array (Option Value), out.slots[dst]? = some (some (.indexed fills.length xs)) ∧
      xs.size = n ∧ ∀ (i : Nat) v, xs[i]? = some (some v) ↔ (i,v) ∈ fills

theorem Run.finished (run : Run id (Array.replicate n .vacant) (fun _ => none) actors fills cells t)
    (returned : ∀ w, t w = none)
    (origin : liveAt s owner = .ok (.opaque "destinations" id))
    (present : m.arenas[id]? = some cells)
    (bound : dst < s.size)
    (executed : runOp policy s m (.destination (.finish dst owner)) = .ok out) :
    Recovered id dst n fills cells out := by
  obtain ⟨covers,length,residents,unique,count⟩ := run.sound (empty_covers n)
  have settled : ∀ i : Nat, cells[i]? ≠ some .reserved := by
    intro i held
    obtain ⟨w,ticket⟩ := covers.claimed held
    rw [returned] at ticket
    cases ticket
  obtain ⟨root,fromOwner,rest⟩ := Result.bind_ok executed
  obtain ⟨_,read,matchRoot⟩ := Result.bind_ok fromOwner
  rw [origin] at read
  cases Except.ok.inj read
  cases matchRoot
  simp only [lookup present,finish_count,pure,Except.pure,Except.ok.injEq] at rest
  subst out
  refine ⟨settled,unique,rfl,Std.HashMap.getElem?_erase_self,Destination.finish cells,?_,?_,?_⟩
  · simp [count,bound,Array.countP_replicate,occupied]
  · simpa [Destination.finish] using length
  · intro i v
    rw [finish_item,residents]
    have absent : (Array.replicate n (Cell.vacant : Cell Value))[i]? ≠ some (.filled v) := by
      intro bad
      obtain ⟨_,hit⟩ := Array.getElem?_eq_some_iff.mp bad
      simp at hit
    simp [absent]

end Vive.Core.Destination
