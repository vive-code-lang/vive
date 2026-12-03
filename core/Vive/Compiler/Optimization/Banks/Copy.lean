-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Ticks
import Vive.Core.Reference.BankLifetime.Updates

/-! Interpret a bank copy through the values of its owner slots and
its three word operands. The copy preserves each bank identity and
saved-word stack even when the input and output ranges overlap. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
open BankLifetime (overlay epoch physical_at)
variable {id : Nat} {fresh : Array UInt64}
variable {s : Slots} {ls : Rows} {dst src : Nat} {off start n : Arg}
abbrev Payload := Nat × Array UInt64

def owner : Option Value → Option Payload
  | some (.owner id cells) => some (id,cells)
  | _ => none

private theorem present (h : owner x = some (id,cells)) : x = some (.owner id cells) := by
  unfold owner at h
  split at h <;> cases h
  rfl

private theorem other (h : owner x = none) : (overlay row x).val.kind ≠ System.Kind.owner := by
  cases x with
  | none => intro impossible; cases impossible
  | some v => cases v <;> first | contradiction | intro impossible; cases impossible

/-- A missing operand faults. Two valid owners and an out-of-bounds
range give the ordinary refusal. The copy reads the original source
even when the two operands share a slot. -/
def segment (dst src : Option Value) (i j n : Nat) : Option (Option Payload) := do
  let (id,a) ← owner dst
  let (_,b) ← owner src
  return if i+n ≤ a.size ∧ j+n ≤ b.size then some (id,a.extract 0 i ++ b.extract j (j+n) ++ a.extract (i+n) a.size) else none

def copied (s : Slots) (d : Nat) (off : Arg) (src : Nat) (idx count : Arg) : Option (Option Payload) := do
  let i ← (readArg s off).toOption
  let j ← (readArg s idx).toOption
  let n ← (readArg s count).toOption
  segment s[d]! s[src]! i.toNat j.toNat n.toNat

private def patched (row : System.Row) (cells : Array UInt64) := {row with val := .owner (epoch row) cells}

def copyRows (s : Slots) (ls : Rows) (d : Nat) (p : Option Payload) : System.State :=
  let rows := physical s ls
  match p,ls[d]? with
  | some (_,cells),some row => rows.set d (patched row cells)
  | _,_ => rows

def copySlots (s : Slots) (d : Nat) : Option Payload → Slots
  | some (id,cells) => s.set! d (some (.owner id cells))
  | none => s

private theorem calc_copy (xd : dst < ls.size) (xs : src < ls.size) (width : s.size = ls.size) :
    System.exec (.copy dst off src start n) (physical s ls) flag =
      (copied s dst off src start n).map (fun out => (out.isSome,copyRows s ls dst out)) := by
  simp only [System.exec,physical_at,getElem?_pos ls dst xd,getElem?_pos ls src xs,Option.map_some,reads width,copied]
  cases (readArg s off).toOption <;> try rfl
  cases (readArg s start).toOption <;> try rfl
  cases (readArg s n).toOption <;> try rfl
  simp only [bind,Option.bind]
  rename_i u v len
  unfold segment
  cases a : owner s[dst]! with
  | none => simp [other (row := ls[dst]) a]
  | some pair =>
    rcases pair with ⟨id,cells⟩
    cases b : owner s[src]! with
    | none => simp [other (row := ls[src]) b]
    | some data =>
      rcases data with ⟨id',source⟩
      rw [present a,present b]
      simp [copyRows,xd,overlay,System.Row.copy?,System.Val.kind,patched]
      by_cases room : u.toNat+len.toNat ≤ cells.size ∧ v.toNat+len.toNat ≤ source.size <;> simp [room]

private theorem ranges (h : copied s dst off src start n = some (some (id,fresh))) :
    ∃ old, s[dst]! = some (.owner id old) ∧ fresh.size = old.size := by
  unfold copied segment at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨⟨_,_⟩,got,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some.mp h
  simp only [Option.pure_def] at h
  split at h <;> cases h
  refine ⟨_,present got,?_⟩
  simp [Array.size_extract]
  omega

theorem copied_event (success : copied s dst off src start n = some out) :
    Provider.Observed decl (.bank (.copy dst off src start n)) s out.isSome (copySlots s dst out) := by
  cases out with
  | none => exact .noCopy
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,hold,len⟩ := ranges success
    exact .copied hold len

theorem copy_keys (d : Nat) (out : Option Payload) : keys (copyRows s ls d out).toArray = keys ls := by
  unfold copyRows
  dsimp only
  split <;> try exact pop_keys
  rename_i _ _ row found
  simp only [keys,Array.toArray_toList,List.map_set,keys_physical]
  have eq : (keys ls)[d]? = some (key row) := by simp [keys,found]
  obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp eq
  change (keys ls).set d (key row) = _
  rw [←same,List.set_getElem_self]

variable {a : Context}
theorem copy_tick (site : a.proc.code[pc]? = some (.step (.bank (.copy dst off src start n)) y bad))
    (d : dst < ls.size) (o : src < ls.size) (width : s.size = ls.size) :
    tick p cfg policy i (state a pc s held ls w) =
      (copied s dst off src start n).bind fun out =>
        state a (if out.isSome then y else bad) (copySlots s dst out) held (copyRows s ls dst out).toArray w := by
  rw [active_tick]
  simp only [atFrame,Scheduler.active,hit site,runBank,IR.BankOp.model,calc_copy d o width]
  cases x : copied s dst off src start n with
  | none => rfl
  | some payload =>
    cases payload with
    | none => rfl
    | some v =>
      rcases v with ⟨id,cells⟩
      obtain ⟨_,owns,_⟩ := ranges x
      have inside : dst < (physical s ls).length := by simpa [physical] using d
      simp [copySlots,copyRows,patched,d,owns,inside,state,atFrame,pure,Except.pure,bind,Except.bind,Except.toOption]

end Vive.Compiler.Optimization.Banks
