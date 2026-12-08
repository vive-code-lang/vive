import Vive.Core.ReferenceFacts
import Vive.Core.RepeatedStoreBounds
import Vive.Core.WordUpdateBounds

namespace Vive.Core.IndexedFill
open Reference Reference.Machine RepeatedStores

inductive Guard where
  | below
  | untilEqual

def Guard.instr (g : Guard) (i : Nat) (bound : Arg) (store finish : Nat) : Instr :=
  match g with
  | .below => .step (.cmp .lt (.reg i) bound) store finish
  | .untilEqual => .step (.cmp .eq (.reg i) bound) finish store

structure Loop (p : CheckedProc) (head : Nat) where
  guard : Guard
  index : Nat
  view : Nat
  bound : Arg
  value : Arg
  finish : Nat
  distinct : view ≠ index
  stable : bound ≠ .reg index ∧ value ≠ .reg index
  steps : ∃ store inc back storeNo incNo,
    p.code[head]? = some (guard.instr index bound store finish) ∧
    p.code[store]? = some (.step (.byteStore view (.reg index) value .u8) inc storeNo) ∧
    WordUpdate.At p inc index 1 back incNo ∧
    p.code[back]? = some (.jump head)

private theorem Guard.check (g : Guard) (hit : proc.code[pc]? = some (g.instr i bound store finish))
    (index : readArg s (.reg i) = .ok first) (limit : readArg s bound = .ok stop) (ordered : first ≤ stop) :
    advance program policy ⟨proc,pc,s⟩ stack m =
      .ok (.next ⟨proc,if first < stop then store else finish,s⟩ stack m) := by
  cases g with
  | below =>
    simp [advance,hit,Guard.instr,runOp,index,limit,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]
  | untilEqual =>
    by_cases earlier : first < stop
    · have different : first ≠ stop := fun same => by subst stop; simp at earlier
      simp [advance,hit,Guard.instr,runOp,index,limit,IR.Cmp.eval,earlier,different,bind,pure,Except.bind,Except.pure]
    · have same : first = stop := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.le_iff_toNat_le] at ordered
        rw [UInt64.lt_iff_toNat_lt] at earlier
        omega
      simp [advance,hit,Guard.instr,runOp,index,limit,IR.Cmp.eval,same,bind,pure,Except.bind,Except.pure]

private theorem Loop.lap (loop : Loop proc head) {view : ByteView} (first stop : Nat) (earlier : first < stop)
    (representable : stop < UInt64.size) (room : stop ≤ view.length)
    (index : readArg s (.reg loop.index) = .ok first.toUInt64)
    (limit : readArg s loop.bound = .ok stop.toUInt64) (descriptor : readByteView s loop.view = .ok view)
    (value : readArg s loop.value = .ok word) (fits : word ≤ ByteLayout.u8.maxValue) (external : view.external) :
    exec program policy (4+fuel) ⟨proc,head,s⟩ stack m =
      exec program policy fuel ⟨proc,head,s.set! loop.index (some (.word (first+1).toUInt64))⟩ stack
        (writeField view m first word .u8) := by
  obtain ⟨store,inc,back,no₁,no₂,test,write,bump,jump⟩ := loop.steps
  have encode : first.toUInt64.toNat = first := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (Nat.lt_trans earlier representable)]
  have stopWord : stop.toUInt64.toNat = stop := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt representable]
  have lt : first.toUInt64 < stop.toUInt64 := UInt64.lt_iff_toNat_lt.mpr (by rwa [encode,stopWord])
  have a := loop.guard.check (program := program) (policy := policy) (stack := stack) (m := m)
    test index limit (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)))
  rw [if_pos lt] at a
  let mem := writeField view m first word .u8
  let slots := s.set! loop.index (some (.word (first+1).toUInt64))
  have storeOk := run_store_field (policy := policy) (m := m) descriptor index value
    (by simp only [encode,ByteLayout.bytes]; omega : first.toUInt64.toNat+ByteLayout.u8.bytes ≤ view.length) fits external
  rw [encode] at storeOk
  have b : advance program policy ⟨proc,store,s⟩ stack m = .ok (.next ⟨proc,inc,s⟩ stack mem) := by
    simp [advance,write,storeOk,mem,bind,pure,Except.bind,Except.pure]
  have one : readArg s (.lit 1) = .ok 1 := rfl
  have bumpOk : runOp policy s mem (.bin .add loop.index (.reg loop.index) (.lit 1)) =
      .ok ⟨true,slots,mem⟩ := by
    simp only [runOp,index,one,IR.Bin.eval,bind,pure,Except.bind,Except.pure,slots,UInt64.ofNat_add]
    rfl
  have c : advance program policy ⟨proc,inc,s⟩ stack mem = .ok (.next ⟨proc,back,slots⟩ stack mem) :=
    bump.advance_eq bumpOk
  have d : advance program policy ⟨proc,back,slots⟩ stack mem = .ok (.next ⟨proc,head,slots⟩ stack mem) := by
    simp [advance,jump,bind,pure,Except.bind,Except.pure]
  rw [Nat.add_comm 4 fuel]
  simp only [exec,a,b,c,d,bind,Except.bind]
  rfl

/-- A nonempty, fully covered byte interval has the exact ordered memory
    update and exit cursor of the source loop. Each byte consumes four source
    instructions, followed by one last header test at the exclusive bound. -/
theorem Loop.exec_complete (loop : Loop proc head) {view : ByteView} (first n : Nat) (nonempty : 0 < n)
    (representable : first+n < UInt64.size) (room : first+n ≤ view.length)
    (index : readArg s (.reg loop.index) = .ok first.toUInt64)
    (limit : readArg s loop.bound = .ok (first+n).toUInt64)
    (descriptor : readByteView s loop.view = .ok view) (value : readArg s loop.value = .ok word)
    (fits : word ≤ ByteLayout.u8.maxValue) (external : view.external) :
    exec program policy (4*n+1+fuel) ⟨proc,head,s⟩ stack m =
      exec program policy fuel ⟨proc,loop.finish,s.set! loop.index (some (.word (first+n).toUInt64))⟩ stack
        (fill view word .u8 n first m) := by
  induction n generalizing first s m with
  | zero => omega
  | succ n ih =>
    let next := s.set! loop.index (some (.word (first+1).toUInt64))
    let mem := writeField view m first word .u8
    have inside : loop.index < s.size := by
      by_cases h : loop.index < s.size
      · exact h
      · have miss := Array.getElem?_eq_none (xs := s) (Nat.le_of_not_lt h)
        simp [readArg,liveAt,miss,bind,Except.bind] at index
    have idx : readArg next (.reg loop.index) = .ok (first+1).toUInt64 := by
      simp [next,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,
        bind,pure,Except.bind,Except.pure]
    have bound : readArg next loop.bound = .ok (first+(n+1)).toUInt64 :=
      (readArg_set_word_other loop.bound loop.stable.1 s _).trans limit
    have step := loop.lap first (first+(n+1)) (by omega) representable room index limit descriptor value fits external
      (program := program) (policy := policy) (stack := stack) (m := m) (fuel := 4*n+1+fuel)
    rw [show 4*(n+1)+1+fuel = 4+(4*n+1+fuel) by omega,step]
    cases n with
    | zero =>
      obtain ⟨store,_,_,_,_,test,_⟩ := loop.steps
      have exit := loop.guard.check (program := program) (policy := policy) (stack := stack) (m := mem)
        test idx bound (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
      simp only [Nat.zero_add] at exit
      change exec program policy (1+fuel) ⟨proc,head,next⟩ stack mem = _
      rw [Nat.add_comm 1 fuel]
      simp only [exec,exit,bind,Except.bind]
      simp [fill,next,mem,ByteLayout.bytes]
    | succ k =>
      have endAddr : (first+1)+(k+1) = first+(k+2) := by omega
      have desc : readByteView next loop.view = .ok view := by
        simpa [next,readByteView,liveAt,Array.set!_eq_setIfInBounds,Ne.symm loop.distinct] using descriptor
      have val := (readArg_set_word_other loop.value loop.stable.2 s (first+1).toUInt64).trans value
      have rest := ih (s := next) (m := mem) (first+1) (by omega) (by omega) (by omega) idx
        (by rw [endAddr]; exact bound) desc val
      rw [endAddr] at rest
      simpa only [next,Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds] using rest

end Vive.Core.IndexedFill
