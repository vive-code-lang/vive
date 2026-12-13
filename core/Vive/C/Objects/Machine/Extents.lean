-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks
import Vive.C.Objects.Copy

namespace Vive.C.Objects.Machine
/-- Byte extent of each named allocation, including absent indices. -/
def extents (m : Memory) (i : Nat) := (m[i]?).map ByteArray.size

theorem extent_update {m : Memory} {i : Nat} (found : m[i]? = some d) (same : x.size = d.size) :
    extents (m.set! i x) = extents m := by
  have fit := (Array.getElem?_eq_some_iff.mp found).1
  funext j
  by_cases eq : i = j
  · subst j
    simp [extents,found,same,fit]
  · simp [extents,eq]

private theorem moves (ran : Copies.exec xs src dst from_ to_ width = some bytes) : bytes.size = dst.size := by
  obtain ⟨_,_,rfl'⟩ := Option.bind_eq_some.mp ran
  cases rfl'
  unfold Copies.apply
  apply List.foldlRecOn (motive := fun v : ByteArray => v.size = dst.size)
  · rfl
  · intro v eq item _; exact memcpy_size.trans eq

local macro "strip " h:ident : tactic => `(tactic| (obtain ⟨_,_, $h:ident⟩ := Option.bind_eq_some.mp $h; try simp only [bind,pure,Option.pure_def,Option.some_bind] at $h:ident))

theorem effects {env : Inputs α} (cmd : Command) (ran : cmd.exec env heap = some val) : extents val.regions = extents heap := by
  cases cmd <;> simp only [Command.exec] at ran
  case reborrow | fill => strip ran; cases ran; rfl
  case window =>
    strip ran; strip ran; strip ran; strip ran
    split at ran <;> cases ran <;> rfl
  case project =>
    strip ran; strip ran
    simp only [Objects.project,bind,pure,Option.pure_def,Option.some_bind] at ran
    split at ran
    · cases ran; rfl
    · strip ran; strip ran; split at ran <;> cases ran <;> rfl
  case read =>
    strip ran; strip ran
    simp only [Objects.read,bind,pure,Option.pure_def,Option.some_bind] at ran
    split at ran
    · cases ran; rfl
    · strip ran; strip ran; strip ran; split at ran <;> cases ran <;> rfl
  case write =>
    strip ran; strip ran
    simp only [Objects.write,bind,pure,Option.pure_def,Option.some_bind] at ran
    split at ran
    · cases ran; rfl
    · strip ran
      obtain ⟨_,found,ran⟩ := Option.bind_eq_some.mp ran
      obtain ⟨_,copied,done⟩ := Option.bind_eq_some.mp ran
      cases done
      exact extent_update found (moves copied)

def Status.keeps (m : Memory) : Status → Prop
  | .running f => extents f.heap = extents m
  | .fault _ bytes | .returned _ _ bytes => extents bytes = extents m
  | .undefined => True

private theorem storedBytes (h : Views.Packed.store host d m i skip l x = some out) :
    extents out = extents m := by
  obtain ⟨p,hit,done⟩ := Option.bind_eq_some.mp h
  cases Option.some.inj done
  have pos : p.region < m.size := by
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,test,done⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj done
    simp [guard] at test
    exact test.1
  apply extent_update (getElem?_pos m _ pos)
  rw [getElem!_pos m _ pos]
  apply List.foldlRecOn (motive := fun v : ByteArray => v.size = m[p.region].size)
  · rfl
  · intro v eq item _; simpa [ByteArray.set!,ByteArray.size] using eq

private theorem accessed (h : access vs v heap base tr cond_ = some f) : extents f.heap = extents heap := by
  unfold access at h
  strip h; split at h
  · strip h; strip h; split at h
    · strip h; strip h; cases h; rfl
    · strip h; strip h
      obtain ⟨_,put,ok⟩ := Option.bind_eq_some.mp h
      cases ok
      exact storedBytes put
  · strip h; cases h; rfl

theorem packedExtents (h : packed host vs s heap t = some f) : extents f.heap = extents heap := by
  unfold packed at h
  strip h; strip h; strip h
  split at h
  · cases h; rfl
  · strip h
    split at h
    · strip h; strip h; cases h; rfl
    · strip h; strip h
      obtain ⟨_,store,done⟩ := Option.bind_eq_some.mp h
      cases done
      exact storedBytes store

theorem keepsBlock (b : Block) (h : b.eval vs v heap base = some out) : Status.keeps heap out := by
  cases b <;> simp only [Block.eval] at h
  case ret | jump => cases h; rfl
  case branch | fragment => strip h; cases h; rfl
  case assign => strip h; strip h; cases h; rfl
  case equal => strip h; strip h; strip h; strip h; cases h; rfl
  case byte =>
    obtain ⟨f,get,rfl⟩ := Option.map_eq_some'.mp h
    exact accessed get
  case packed =>
    obtain ⟨f,get,rfl⟩ := Option.map_eq_some'.mp h
    exact packedExtents get
  case object =>
    obtain ⟨f,get,rfl⟩ := Option.map_eq_some'.mp h
    obtain ⟨_,ran,done⟩ := Option.bind_eq_some.mp get
    strip done; cases done
    exact effects _ ran

theorem keepsStep : Status.keeps f.heap (step w base f) := by
  unfold step
  cases get : (w.fetch f.label).bind (Block.eval w.worker.vars f.slots f.heap base) with
  | none => exact trivial
  | some out =>
    obtain ⟨b,_,val⟩ := Option.bind_eq_some.mp get
    exact keepsBlock b val

theorem keeps (fuel : Nat) : Status.keeps f.heap (execute w base fuel f) := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    have ok := keepsStep (w := w) (base := base) (f := f)
    rw [execute]
    cases eq : step w base f <;> rw [eq] at ok
    case returned | fault | undefined => exact ok
    case running next =>
      change Status.keeps f.heap (execute w base fuel next)
      have more := ih (f := next)
      cases end_ : execute w base fuel next <;> rw [end_] at more
      case running | returned | fault => exact Eq.trans more ok
      case undefined => exact trivial

theorem widths (done : run u sym base fuel values m = .returned flag out last) : extents last = extents m := by
  unfold run at done
  split at done
  · cases done
  · rename_i w h
    have proof := keeps fuel (f := initial w values m) (w := w) (base := base)
    rw [done] at proof
    exact proof

end Vive.C.Objects.Machine
