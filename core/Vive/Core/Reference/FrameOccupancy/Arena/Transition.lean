-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames
import Vive.Core.Reference.FrameOccupancy.Arena.Balance

namespace Vive.Core.Reference.Ownership.Arena
open Destination FrameOccupancy.Composition

abbrev Operation := DestinationOp Nat Arg

def element (d : Proc) (op : Operation) : Ty :=
  let i := match op with
    | .prepare pool _ | .finish _ pool => pool
    | .claim ticket .. | .fill _ ticket _ | .cancel _ ticket => ticket
  match (Check.slotAt d i).ty with
  | .destination t | .destinations t => t
  | _ => .word

def Binds (d : Proc) (t : Ty) (view ticket : Nat) : Prop :=
  (Check.slotAt d view).ty = .ref (.destinations t) ∧ (Check.slotAt d ticket).ty = .destination t ∧
    (Check.slotAt d ticket).exactRoot? = some (Check.slotAt d view).name

instance : Decidable (Binds d t view ticket) := by unfold Binds; infer_instance

/-- The physical ticket is a word. Its type and exact view come from
    the declaration and cannot be inferred from those bits. -/
def Signature (rs : List Record) (d : Proc) (row : Facts) (t : Ty) : Operation → Prop
  | .prepare dst _ => row[dst]! = .vacant ∧ (Check.slotAt d dst).ty = .destinations t
  | .claim ticket view _ => Binds d t view ticket ∧ row[ticket]! = .vacant
  | .cancel view ticket => Binds d t view ticket
  | .fill view ticket item => Binds d t view ticket ∧ ticket ≠ item ∧
      (Check.slotAt d item).ty = t ∧ row[item]!.fits (layout rs t)
  | .finish dst src => row[dst]! = .vacant ∧ (Check.slotAt d src).ty = .destinations t ∧
      (Check.slotAt d dst).ty = .slots t

instance : Decidable (Signature rs d row t op) := by cases op <;> unfold Signature <;> infer_instance

def effects (row : Facts) (t : Ty) : Operation → Edges
  | .prepare p _ => ⟨row.set! p (.data (.pool t)),some row⟩
  | .claim i _ _ => ⟨row.set! i (.data .word),some row⟩
  | .fill _ ticket item => ⟨(row.set! ticket .vacant).set! item .vacant,none⟩
  | .cancel _ ticket => ⟨row.set! ticket .vacant,none⟩
  | .finish dst src => ⟨(row.set! src .vacant).set! dst (.data (.indexed t)),none⟩

structure Opened (tags : Tags) (t : Ty) (m : Memory) (id : Nat) (xs : Cells) : Prop where
  arena : m.arenas[id]? = some xs
  tag : tags id = t

theorem Opened.read {id : Nat} (hit : Opened tags t m id xs) : m.arenas[id]! = xs := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,hit.arena]
  rfl

structure Ticket (slots : Slots) (view slot id : Nat) (pool : Cells) : Prop where
  parent : liveAt slots view = .ok (.reference (.opaque "destinations" id))
  index : ∃ w, slots[slot]! = some (.word w) ∧ pool[w.toNat]? = some .reserved

/-- Per-arena reservation histories discharge the exact precondition for
    a settlement. No runtime test of a reserved bit is needed. -/
theorem ticket_of_history {id : Nat}
    (history : Destination.Run id initial before actors fills cells now) (start : Covers initial before)
    (parent : liveAt s view = .ok (.reference (.opaque "destinations" id)))
    (active : now who = some i) (value : ticketIndex s ticket = some i) :
    Ticket s view ticket id cells := by
  refine ⟨parent,?_⟩
  unfold ticketIndex at value
  split at value
  · rename_i n read
    cases Option.some.inj value
    exact ⟨n,by rw [CallInventory.value_eq_join,read],(history.sound start).1.held active⟩
  · contradiction

inductive Access (tags : Tags) (t : Ty) (s : Slots) (m : Memory) : Operation → Prop where
  | prepare : Access tags t s m (.prepare p n)
  | claim {id : Nat} (lookup : Opened tags t m id xs)
      (root : liveAt s view = .ok (.reference (.opaque "destinations" id))) :
      Access tags t s m (.claim dst view n)
  | fill {id : Nat} (lookup : Opened tags t m id xs) (ticket : Ticket s view tok id xs) :
      Access tags t s m (.fill view tok item)
  | cancel {id : Nat} (lookup : Opened tags t m id xs) (ticket : Ticket s view tok id xs) :
      Access tags t s m (.cancel view tok)
  | finish {id : Nat} (lookup : Opened tags t m id xs)
      (root : liveAt s pool = .ok (.opaque "destinations" id)) (settled : .reserved ∉ xs) :
      Access tags t s m (.finish dst pool)

private theorem free (seen : Matches rs args row s) (h : row[i]! = .vacant) :
    i < s.size ∧ s[i]! = none := by
  have empty := seen.slot i
  rw [h] at empty
  exact ⟨within seen (by rw [h]; rfl),empty⟩

private theorem read_ticket {slot : Nat} (at_ : s[slot]! = some (.word n)) :
    readArg s (.reg slot) = .ok n := by
  rw [CallInventory.value_eq_join] at at_
  simp only [readArg,liveAt,at_,bind,Except.bind,pure,Except.pure]

theorem transfer (seen : Matches rs args row s) (typed : Signature rs d row t op)
    (world : Valid rs tags m) (access : Access tags t s m op)
    (raw : runOp policy s m (.destination op) = .ok out) :
    (effects row t op).observed rs args out ∧ Valid rs tags out.mem ∧ Step s m out := by
  cases access
  case prepare =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    cases h : Reference.request policy m n.toNat with
    | mk ok other =>
      have stayed := unchanged_request h
      have valid := world.keep stayed
      cases ok <;> simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        bind,Except.bind,pure,Except.pure,Except.ok.injEq] at done <;> subst out
      · exact ⟨⟨_,rfl,seen⟩,valid,Balance.lift (Ownership.refused h) stayed⟩
      · obtain ⟨room,empty⟩ := free seen typed.1
        exact ⟨seen.put _ (Fact.stored .pool),valid.fresh _,fresh room empty h⟩
  case' claim lookup root => skip
  case' finish lookup root _ => skip
  case' fill lookup token => have root := token.parent
  case' cancel lookup token => have root := token.parent
  all_goals
    obtain ⟨age,shapes⟩ := world _ _ lookup.arena
    obtain ⟨_,arena,step⟩ := Result.bind_ok raw
    obtain ⟨_,read,got⟩ := Result.bind_ok arena
    rw [root] at read
    cases read; cases got
  case claim =>
    obtain ⟨n,_,done⟩ := Result.bind_ok step
    simp only [lookup.read] at done
    split at done
    · rename_i cells found
      cases done
      refine ⟨seen.put _ (Fact.stored .word),world.replace age ?_,claim age lookup.arena found (free seen typed.2).2⟩
      unfold Typed; rw [reserved found]; exact shapes
    · cases done
      exact ⟨⟨_,rfl,seen⟩,world,Balance.lift (unchanged _ _) ⟨rfl,rfl⟩⟩
  case finish =>
    simp only [lookup.read,pure,Except.pure,Except.ok.injEq] at step
    subst out
    obtain ⟨room,empty⟩ := free seen typed.1
    rw [lookup.tag] at shapes
    exact ⟨(seen.put _ (f := .vacant) rfl).put _ (Fact.stored (.indexed shapes (count _).symm)),
      world.erase, close age lookup.arena (source_slot root) room empty⟩
  all_goals
    obtain ⟨word,load,held⟩ := token.index
    obtain ⟨_,index,done⟩ := Result.bind_ok step
    rw [read_ticket load] at index
    cases index
  case fill =>
    obtain ⟨v,read,put⟩ := Result.bind_ok done
    simp only [lookup.read,pure,Except.pure,Except.ok.injEq] at put
    subst out
    obtain ⟨_,saw,ok⟩ := Fact.shaped (seen.slot _) typed.2.2.2
    have item := source_slot read
    cases Option.some.inj (saw.symm.trans item)
    rw [←lookup.tag] at ok
    exact ⟨(seen.put _ (f := .vacant) rfl).put _ (f := .vacant) rfl,
      world.replace age (shapes.settle (some v) (by rintro _ same; cases same; exact ok)),
      fill age lookup.arena load held item typed.2.1⟩
  case cancel =>
    simp only [lookup.read,pure,Except.pure,Except.ok.injEq] at done
    subst out
    exact ⟨seen.put _ (f := .vacant) rfl,world.replace age (shapes.settle none (by simp)),
      cancel age lookup.arena load held⟩

end Vive.Core.Reference.Ownership.Arena
