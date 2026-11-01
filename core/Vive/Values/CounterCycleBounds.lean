import Vive.Values.Optimize.CounterCycles
import Vive.Values.Reference.Machine

namespace Vive.Values.CounterCycles
open Reference Reference.Machine

private theorem read_stable (a : Arg) (away : a ≠ .reg i) (s : Slots) (x : UInt64) :
    readArg (s.set! i (some (.word x))) a = readArg s a := by
  cases a with
  | lit => rfl
  | reg j =>
    have ne : i ≠ j := fun same => away (by rw [same])
    simp [readArg,liveAt,Array.set!_eq_setIfInBounds,ne]

private theorem exec_distance (a : Analysis proc) (n : Nat) (chosen : a.at? pc = some k)
    (index : readArg s (.reg k.index) = .ok first) (limit : readArg s k.limit = .ok stop)
    (distance : stop.toNat - first.toNat = n) :
    exec program policy (3*n+1+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,k.finish,
        if first < stop then s.set! k.index (some (.word stop)) else s⟩ stack m := by
  induction n generalizing pc first s with
  | zero =>
    obtain ⟨leg,key,_⟩ := a.step chosen
    obtain ⟨inc,_,_,test,_,_⟩ := leg.edges
    rw [key] at test
    have past : ¬ first < stop := by rw [UInt64.lt_iff_toNat_lt]; omega
    have exit : advance program policy ⟨proc,pc,s⟩ stack m =
        .ok (.next ⟨proc,k.finish,s⟩ stack m) := by
      simp [advance,test,runOp,index,limit,IR.Cmp.eval,past,bind,pure,Except.bind,Except.pure]
    simp [Nat.add_comm 1 fuel,exec,exit,past,bind,Except.bind]
  | succ n ih =>
    obtain ⟨leg,key,selected⟩ := a.step chosen
    obtain ⟨inc,back,_,test,bump,jump⟩ := leg.edges
    have stable := leg.stable
    rw [key] at stable test bump
    have below : first < stop := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have exactInc : (first+1).toNat = first.toNat+1 := by
      rw [UInt64.toNat_add,Nat.mod_eq_of_lt]
      · rfl
      · have fit := UInt64.toNat_lt stop
        change first.toNat + 1 < 2^64
        omega
    let next := s.set! k.index (some (.word (first+1)))
    have testOk : advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,inc,s⟩ stack m) := by
      simp [advance,test,runOp,index,limit,IR.Cmp.eval,below,bind,pure,Except.bind,Except.pure]
    have one : readArg s (.lit 1) = .ok 1 := rfl
    have bumpOk : advance program policy ⟨proc,inc,s⟩ stack m = .ok (.next ⟨proc,back,next⟩ stack m) := by
      simp [advance,bump,runOp,index,one,IR.Bin.eval,next,bind,pure,Except.bind,Except.pure]
    have jumpOk : advance program policy ⟨proc,back,next⟩ stack m =
        .ok (.next ⟨proc,leg.next,next⟩ stack m) := by
      simp [advance,jump,bind,pure,Except.bind,Except.pure]
    have inside : k.index < s.size := by
      by_cases h : k.index < s.size
      · exact h
      · have miss := Array.getElem?_eq_none (xs := s) (Nat.le_of_not_lt h)
        simp [readArg,liveAt,miss,bind,Except.bind] at index
    have after : readArg next (.reg k.index) = .ok (first+1) := by
      simp [next,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,
        bind,pure,Except.bind,Except.pure]
    have bound := (read_stable k.limit stable s (first+1)).trans limit
    have rest := ih selected after bound (by omega)
    rw [show 3*(n+1)+1+fuel = (3*n+1+fuel)+3 by omega]
    simp only [exec,testOk,bumpOk,jumpOk,bind,Except.bind,if_pos below]
    rw [rest]
    by_cases more : first+1 < stop
    · simp [more,next,Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
    · have equal : first+1 = stop := UInt64.toNat_inj.mp (by
        rw [UInt64.lt_iff_toNat_lt] at more; omega)
      simp [more,next,equal]

/-- Every selected header reaches its original exit after exactly one test
    and three machine instructions per missing unit. No memory or continuation
    changes, and the only updated slot holds the original bound. -/
theorem Analysis.exec_exit (a : Analysis proc) (chosen : a.at? pc = some k)
    (index : readArg s (.reg k.index) = .ok first) (limit : readArg s k.limit = .ok stop) :
    exec program policy (3*(stop.toNat-first.toNat)+1+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,k.finish,
        if first < stop then s.set! k.index (some (.word stop)) else s⟩ stack m :=
  exec_distance a _ chosen index limit rfl

/-- A comparison can enter either header of one region. Both continuations
    consume the same number of source steps and reach identical frames. -/
theorem Analysis.exec_sameEntry (a : Analysis proc) (left : a.at? yes = some k)
    (same : a.sameEntry yes no = true)
    (index : readArg s (.reg k.index) = .ok first) (limit : readArg s k.limit = .ok stop) :
    exec program policy (3*(stop.toNat-first.toNat)+1+fuel) ⟨proc,yes,s⟩ stack m =
      exec program policy (3*(stop.toNat-first.toNat)+1+fuel) ⟨proc,no,s⟩ stack m := by
  have right : a.at? no = some k := by simpa [Analysis.sameEntry,left] using same
  rw [a.exec_exit left index limit,a.exec_exit right index limit]

end Vive.Values.CounterCycles
