-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression

/-! Pure word expressions reach an ordinary exit. Their correspondence
    theorem does not depend on assuming termination. -/
namespace Vive.Compiler.Correspondence
open Core Reference Reference.Machine

def Action.pure : Action → Bool
  | .binary .. | .divide .. | .test .. => true
  | _ => false

private structure Ready (shape : Shape) (slots : Slots) : Prop where
  size : shape.size = slots.size
  read : ∀ i : Nat, shape[i]! ≠ .vacant → ∃ x, slots[i]? = some (some (.word x))

private theorem Ready.arg (ready : Ready shape slots) (live : shape.read a ≠ .vacant) :
    ∃ x, readArg slots a = .ok x := by
  cases a with
  | lit w => exact ⟨w,rfl⟩
  | reg i =>
    obtain ⟨w,h⟩ := ready.read i live
    exact ⟨w,by simp [readArg,liveAt,h,bind,Except.bind,pure,Except.pure]⟩

private theorem Ready.put (r : Ready shape slots) (k : Nat)
    (typed : sym ≠ .vacant → ∃ w, v = some (.word w)) :
    Ready (shape.set! k sym) (slots.set! k v) := by
  refine ⟨by simpa using r.size,fun i h => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds] at h ⊢
  by_cases same : k = i
  · subst k
    by_cases inside : i < shape.size
    · have valid : i < slots.size := by rwa [←r.size]
      simpa [inside,valid] using typed (by simpa [inside] using h)
    · have outside : ¬i < slots.size := by rwa [←r.size]
      simp [inside] at h
      exact (h rfl).elim
  · simp only [Array.getElem?_setIfInBounds_ne same] at h ⊢
    exact r.read i (by simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h)

private theorem Ready.write (r : Ready shape slots) :
    Ready (shape.set! k sym) (slots.set! k (some (.word w))) := r.put k fun _ => ⟨w,rfl⟩

abbrev Words (n : Nat) (args : Slots) := ∀ (i : Nat), i < n → ∃ w, args[i]? = some (some (.word w))

private theorem Ready.entry (vacant : VacantLocals proc locals) (count : args.size = n+1)
    (inputs : Words n args) : Ready (Shape.initial n locals) (entrySlots proc args) := by
  rw [entry_vacant_locals vacant]
  refine ⟨by simp [Shape.initial,Shape.inputs,count]; omega,fun i h => ?_⟩
  by_cases inside : i < n
  · rw [Array.getElem?_append_left (by omega)]
    exact inputs i inside
  · simp only [Shape.initial,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Array.getElem?_append_right (i := i) (xs := Shape.inputs n) (by simp [Shape.inputs]; omega),
      Array.getElem?_replicate] at h
    split at h <;> exact (h rfl).elim

private def Terminates (p : Checked) (policy : RunPolicy) (f : Frame) (m : Memory) :=
  ∃ cost ok out, ∀ k, exec p policy (k+cost) f [] m = .ok (.returned ok out,m)

private theorem finish (ret : q.code[pc]? = some (.ret ok)) :
    Terminates p policy ⟨q,pc,slots⟩ m := by
  refine ⟨1,ok,slots,fun k => ?_⟩
  simp [exec,advance,ret,bind,Except.bind,pure,Except.pure]

private theorem then_ (next : advance p policy f [] m = .ok (.next g [] m))
    (tail : Terminates p policy g m) : Terminates p policy f m := by
  obtain ⟨cost,ok,out,h⟩ := tail
  exact ⟨cost+1,ok,out,fun k => by simpa [←Nat.add_assoc,exec,next,bind,Except.bind] using h k⟩

private theorem progress (trace : Derivation q.code result pc t shape body)
    (eligible : body.actions.all Action.pure = true) (live : Ready shape s) :
    Terminates p policy ⟨q,pc,s⟩ m := by
  induction trace generalizing s with
  | done fetch => exact finish fetch
  | jump fetch _ ih =>
    exact then_ (by simp [advance,fetch,pure,Except.pure]) (ih eligible live)
  | clear fetch _ ih =>
    exact then_ (by simp [advance,fetch,runOp,pure,Except.pure,bind,Except.bind]) (ih eligible (live.put (v := none) _ (by simp)))
  | set fetch reads _ ih =>
    obtain ⟨w,read⟩ := live.arg reads
    exact then_ (by simp [advance,fetch,runOp,read,bind,Except.bind,pure,Except.pure])
      (ih eligible (live.write (w := w)))
  | binary fetch reads next ih =>
    rename_i op _ _ _ _
    obtain ⟨x,a⟩ := live.arg reads.1
    obtain ⟨y,b⟩ := live.arg reads.2
    exact then_ (by simp [advance,fetch,runOp,a,b,bind,Except.bind,pure,Except.pure])
      (ih (by simpa [Meaning.prepend,Action.pure] using eligible) (live.write (w := op.eval x y)))
  | test fetch reads stop next ih =>
    rename_i cmp
    obtain ⟨x,a⟩ := live.arg reads.1
    obtain ⟨y,b⟩ := live.arg reads.2
    cases h : cmp.eval x y with
    | false => exact then_ (by simp [advance,fetch,runOp,a,b,h,bind,Except.bind,pure,Except.pure]) (finish (slots := s) stop.1)
    | true => exact then_ (by simp [advance,fetch,runOp,a,b,h,bind,Except.bind,pure,Except.pure])
                (ih (by simpa [Meaning.prepend,Action.pure] using eligible) live)
  | divide fetch reads stop next ih =>
    obtain ⟨x,a⟩ := live.arg reads.1
    obtain ⟨y,b⟩ := live.arg reads.2
    by_cases zero : y = 0
    · exact then_ (by simp [advance,fetch,runOp,a,b,zero,bind,Except.bind,pure,Except.pure]) (finish (slots := s) stop.1)
    · exact then_ (by simp [advance,fetch,runOp,a,b,zero,bind,Except.bind,pure,Except.pure])
        (ih (by simpa [Meaning.prepend,Action.pure] using eligible)
            ((live.write (w := x/y)).write (w := x%y)))
  | load | store | call => simp [Meaning.prepend,Action.pure] at eligible

theorem Expression.Certificate.progress (cert : Certificate c q)
    (pureWord : cert.body.actions.all Action.pure = true)
    (count : args.size = c.fn.params.size+1) (words : Words c.fn.params.size args)
    (fresh : args[c.fn.params.size]? = some none) :
    ∃ cost ok out, (∀ k, exec p policy (k+cost) (Reference.Machine.frame q args) [] m = .ok (.returned ok out,m)) ∧
      Evaluation p policy cert.body.result cert.body.actions #[args] m ok
        (if ok then out[c.fn.params.size]! else none) m := by
  obtain ⟨cost,ok,r,finished⟩ :=
    Correspondence.progress (p := p) (policy := policy) (m := m) cert.trace pureWord
      (Ready.entry cert.vacant count words)
  exact ⟨cost,ok,r,finished,(cert.run count fresh (finished 0)).2⟩

end Vive.Compiler.Correspondence
