-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Selection
import ViveProofs.Renderer.Groups.Execution
import ViveProofs.Renderer.Product.Source

/-! All source writes of a selected rotation, including those visible
    through later uses of an intermediate slot. -/
namespace ViveProofs.Renderer.Rotation
open Vive.Core Reference Reference.Machine
open MaskedRotate (Run)
open Renderer.Product (write)
open Renderer.Groups (Steps)

structure Values where
  first : UInt64
  count : UInt64
  second : UInt64
  merged : UInt64
  result : UInt64

def values (run : Run) (x n : UInt64) : Values :=
  let first := (shift run.leftFirst).eval x n
  let count := IR.Bin.sub.eval (size run.width) n
  let second := (shift !run.leftFirst).eval x count
  let merged := IR.Bin.bor.eval first second
  ⟨first,count,second,merged,IR.Bin.band.eval merged (mask run.width)⟩

def update (s : Slots) (first : Nat) (run : Run) (v : Values) : Slots :=
  let s := write s first v.first
  let s := write s run.complement v.count
  let s := write s run.second v.second
  let s := write s run.merged v.merged
  write s run.result v.result

def native (left : Bool) (w : WordWidth) (x n : UInt64) : Nat :=
  if left then MaskedRotate.nativeLeftValue w.bits x.toNat n.toNat
  else MaskedRotate.nativeValue w.bits x.toNat (n.toNat % 64)

theorem lane_result (run : Run) (small : run.width ≠ .u64) (x n : UInt64) :
    native run.leftFirst run.width x n = (values run x n).result.toNat := by
  unfold native values
  cases run.leftFirst
  · exact MaskedRotate.narrowed_eq _ small x n
  · exact MaskedRotate.narrowed_left_eq _ small x n

structure Space (run : Run) (first size_ : Nat) : Prop where
  first : first < size_
  complement : run.complement < size_
  second : run.second < size_
  merged : run.merged < size_

variable {q : CheckedProc} {f : Bin} {x n a b : Arg} {s : Slots} {run : Run} {u v : UInt64}
variable {pc dst sub next join last : Nat}

private theorem read_write (ok : i < s.size) : readArg (write s i u) (.reg i) = .ok u := by
  simp [readArg,liveAt,write,Array.set!_eq_setIfInBounds,ok,pure,Except.pure,bind,Except.bind]

private theorem unaffected (apart : x ≠ .reg i) (read : readArg s x = .ok v) :
    readArg (write s i u) x = .ok v := by
  cases x with
  | lit _ => exact read
  | reg j =>
    have ne : i ≠ j := fun eq => apart (by rw [eq])
    simpa [readArg,liveAt,write,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne] using read

theorem first_step (hit : site q pc f dst a b next)
    (first : readArg s a = .ok u) (second : readArg s b = .ok v) :
    advance graph policy ⟨q,pc,s⟩ stack mem = .ok (.next ⟨q,next,write s dst (f.eval u v)⟩ stack mem) := by
  obtain ⟨no,found⟩ := hit
  have ran : runOp policy s mem (.bin f dst a b) = .ok ⟨true,write s dst (f.eval u v),mem⟩ := by
    simp [runOp,first,second,pure,Except.pure,bind,Except.bind,write]
  exact Library.advance_step found ran

private theorem unordered (hit : commutative q pc f dst a b next) (swap : f.eval v u = f.eval u v)
    (first : readArg s a = .ok u) (second : readArg s b = .ok v) :
    advance graph policy ⟨q,pc,s⟩ stack mem = .ok (.next ⟨q,next,write s dst (f.eval u v)⟩ stack mem) := by
  obtain ⟨_,_,order,at_⟩ := hit
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact first_step at_ first second
  · rw [← swap]; exact first_step at_ second first

private theorem width (i : Nat) : (write s i u).size = s.size := by
  simp [write,Array.set!_eq_setIfInBounds]

attribute [local irreducible] Array.set!

theorem Shape.steps (shape : Shape q f dst x n run sub next join last)
    (at_ : site q pc f dst x n sub) (space : Space run dst s.size)
    (hx : readArg s x = .ok u) (hn : readArg s n = .ok v) :
    Steps graph policy (.next ⟨q,pc,s⟩ stack mem) 5
      (.next ⟨q,run.finish,update s dst run (values run u v)⟩ stack mem) := by
  let w := values run u v
  let s₁ := write s dst w.first
  let s₂ := write s₁ run.complement w.count
  let s₃ := write s₂ run.second w.second
  let s₄ := write s₃ run.merged w.merged
  have seen : readArg s₃ (.reg dst) = .ok w.first :=
    unaffected (by simpa using shape.disjoint.symm) (unaffected (by simpa using shape.distinct) (read_write space.first))
  have comp : readArg s₂ (.reg run.complement) = .ok w.count := read_write (by simpa only [width,s₁] using space.complement)
  have sec : readArg s₃ (.reg run.second) = .ok w.second := read_write (by simpa only [width,s₁,s₂] using space.second)
  have merged : readArg s₄ (.reg run.merged) = .ok w.merged := read_write (by simpa only [width,s₁,s₂,s₃] using space.merged)
  rw [shape.direction] at at_
  let moves := fun p src q' dest => advance graph policy ⟨q,p,src⟩ stack mem = .ok (.next ⟨q,q',dest⟩ stack mem)
  have a : moves pc s sub s₁ := first_step at_ hx hn
  have b : moves sub s₁ next s₂ := first_step shape.complement (u := size run.width) rfl (unaffected shape.count hn)
  have c : moves next s₂ join s₃ := first_step shape.opposite (unaffected shape.again (unaffected shape.input hx)) comp
  have d : moves join s₃ last s₄ := unordered shape.merge (UInt64.or_comm _ _) seen sec
  have e : moves last s₄ run.finish (write s₄ run.result w.result) :=
    unordered shape.masked (UInt64.and_comm _ _) merged (v := mask run.width) rfl
  exact .step a (.step b (.step c (.step d (.step e .refl))))

theorem selected_steps (hit : MaskedRotate.afterShift? q f dst x n sub = some run)
    (at_ : site q pc f dst x n sub) (space : Space run dst s.size)
    (hx : readArg s x = .ok u) (hn : readArg s n = .ok v) :
    let computed := values run u v
    Steps graph policy (.next ⟨q,pc,s⟩ stack mem) 5
      (.next ⟨q,run.finish,update s dst run computed⟩ stack mem) ∧
      native run.leftFirst run.width u v = computed.result.toNat := by
  obtain ⟨_,_,_,shape⟩ := selected hit
  exact ⟨shape.steps at_ space hx hn,lane_result run shape.small u v⟩

end ViveProofs.Renderer.Rotation
