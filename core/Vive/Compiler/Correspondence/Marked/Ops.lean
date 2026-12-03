-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Views
import Vive.Compiler.Correspondence.Marked.Stored

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

/-- Track slot transfers and the tag plumbing of a Result. Calls and
comparisons have their own rules because they can consume source actions. -/
def transfer (regs : Registers) : Op → Option (Bool × Registers)
  | .clear dst | .drop dst => some (true, regs.set! dst .vacant)
  | .scalar dst (.project src ⟨true,[]⟩) => some (true, regs.set! dst (.deref regs[src]!))
  | .borrow dst src ⟨false,[]⟩ => some (true, regs.set! dst (.reference regs[src]!))
  | .len dst src => some (true, regs.set! dst (.length regs[src]!))
  | .set dst a => some (true, regs.set! dst (regs.read a))
  | .bin op dst a b => some (true, regs.set! dst (.apply op (regs.read a) (regs.read b)))
  | .move src dst => some (true, (regs.set! src .vacant).set! dst regs[src]!)
  | .inject dst tag [src] =>
    some (true, (regs.set! src .vacant).set! dst (.alternative tag.toUInt64 regs[src]!))
  | .caseOf src tag [dst] false => do
    let .alternative actual payload := regs[src]! | none
    if actual.toNat = tag then some (true, (regs.set! src .vacant).set! dst payload)
    else some (false, regs)
  | _ => none

private theorem inject (match_ : Agrees env regs slots)
    (ran : runOp policy slots m (.inject dst tag [src]) = .ok out) :
    out.ok = true ∧ Agrees env ((regs.set! src .vacant).set! dst (.alternative tag.toUInt64 regs[src]!)) out.slots := by
  cases held : liveAt slots src with
  | error why => simp [runOp, List.mapM_cons, held, bind, Except.bind] at ran
  | ok v =>
    simp [runOp, List.mapM_cons, held, bind, Except.bind, pure, Except.pure] at ran
    cases ran
    refine ⟨rfl, (match_.clear src).put ?_ dst⟩
    simp [Atom.value, match_.live held]

private theorem opened (match_ : Agrees env regs slots)
    (known : regs[src]! = .alternative actual payload)
    (ran : runOp policy slots m (.caseOf src tag [dst] false) = .ok out) :
    if actual.toNat = tag then out.ok = true ∧ Agrees env ((regs.set! src .vacant).set! dst payload) out.slots
    else out.ok = false ∧ Agrees env regs out.slots := by
  obtain ⟨pair, read, done⟩ := Result.bind_ok ran
  obtain ⟨v, used, alt⟩ := Result.bind_ok read
  have found := match_.live used
  rw [known, Atom.value] at found
  simp only [Option.map_eq_some'] at found
  obtain ⟨data, value, rfl⟩ := found
  cases alt
  dsimp only at done
  by_cases h : actual.toNat = tag
  · simp [h, pure, Except.pure] at done
    cases done
    rw [if_pos h]
    exact ⟨rfl, (match_.clear src).put value dst⟩
  · simp [h, pure, Except.pure] at done
    cases done
    rw [if_neg h]
    exact ⟨rfl, match_⟩

theorem Agrees.transfer (agree : Agrees env regs slots) (step : transfer regs op = some (ok, next))
    (ran : runOp policy slots m op = .ok out) : out.ok = ok ∧ Agrees env next out.slots := by
  cases op <;> try contradiction
  case scalar dst op =>
    cases op <;> try contradiction
    case project src path =>
      match path with
      | ⟨true,[]⟩ =>
        cases step
        obtain ⟨_,raw,done⟩ := Result.bind_ok ran
        obtain ⟨v,read,val⟩ := Result.bind_ok raw
        cases val
        cases done
        exact ⟨rfl,agree.put (agree.deref read) dst⟩
      | ⟨false,_⟩ | ⟨true,_::_⟩ => contradiction
  case borrow dst src path =>
    match path with
    | ⟨false,[]⟩ =>
      cases step
      obtain ⟨v,value,state⟩ := Result.bind_ok ran
      cases state
      exact ⟨rfl,agree.put (agree.borrow value) dst⟩
    | ⟨false,_::_⟩ | ⟨true,_⟩ => contradiction
  case len dst src =>
    cases step
    obtain ⟨v,value,state⟩ := Result.bind_ok ran
    cases state
    exact ⟨rfl,agree.put (agree.length value) dst⟩
  case clear dst =>
    cases step
    cases ran
    exact ⟨rfl, agree.clear dst⟩
  case drop dst =>
    cases step
    obtain ⟨_, _, done⟩ := Result.bind_ok ran
    cases done
    exact ⟨rfl, agree.clear dst⟩
  case set dst a =>
    cases step
    obtain ⟨_, got, done⟩ := Result.bind_ok ran
    cases done
    exact ⟨rfl, agree.put (agree.read got) dst⟩
  case move src dst =>
    cases step
    obtain ⟨_, got, done⟩ := Result.bind_ok ran
    cases done
    exact ⟨rfl, (agree.clear src).put (agree.live got) dst⟩
  case bin fn dst a b =>
    cases step
    obtain ⟨_, x, ran⟩ := Result.bind_ok ran
    obtain ⟨_, y, result⟩ := Result.bind_ok ran
    cases result
    exact ⟨rfl, agree.put (Atom.binary_value (agree.read x) (agree.read y)) dst⟩
  case inject dst tag fields =>
    match fields with
    | [src] =>
      cases step
      exact inject agree ran
    | [] | _ :: _ :: _ => contradiction
  case caseOf src tag fields borrowed =>
    match fields with
    | [dst] =>
      cases borrowed <;> try contradiction
      cases known : regs[src]! <;> simp only [Marked.transfer, known] at step <;> try contradiction
      have result := opened agree known ran
      split at step <;> cases step <;> simpa [*] using result
    | [] | _ :: _ :: _ => contradiction

/-- A branching operation tests these symbolic operands. Its success
may create a view. Its refusal retains the original slots. -/
def inspect (regs : Registers) : Op → Option (Test × Registers)
  | .caseOf src tag fields false =>
    if regs[src]! matches .alternative .. then none else regs.matchCase src tag fields
  | .cmp fn a b => some (⟨fn,regs.read a,regs.read b⟩,regs)
  | .openWindow ⟨dst,src,start,count,none⟩ =>
    let child := regs.child src start count
    some (Test.present child,regs.set! dst child)
  | _ => none

theorem Agrees.inspects (agree : Agrees env regs slots) (check : inspect regs op = some (pred,next))
    (ran : runOp policy slots m op = .ok out) :
    pred.value env = some out.ok ∧ Agrees env (if out.ok then next else regs) out.slots := by
  cases op <;> try contradiction
  case caseOf src tag fields borrowed =>
    cases borrowed <;> try contradiction
    simp only [inspect] at check
    split at check <;> try contradiction
    exact agree.matchCase check ran
  case cmp =>
    cases check
    obtain ⟨v,eq⟩ := agree.cmp ran
    exact ⟨v,by simpa [eq] using agree⟩
  case openWindow w =>
    obtain ⟨_,_,_,_,series⟩ := w
    cases series
    · cases check
      exact agree.window ran
    · contradiction

end Vive.Compiler.Correspondence.Marked
