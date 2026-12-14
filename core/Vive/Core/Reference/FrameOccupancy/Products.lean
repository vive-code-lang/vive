-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Values
import Vive.Core.Reference.FrameOccupancy.Moving

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

theorem Matches.packed (seen : Matches records args a s)
    (fits : CanPack records a src ts) (read : src.mapM (liveAt s) = .ok vs) :
    Shaped records (.product ts) (.record vs) := by
  induction src generalizing ts vs with
  | nil =>
    cases ts <;> cases read
    · exact .product rfl (by simp)
    · simp [CanPack] at fits
  | cons i rest ih =>
    cases ts with
    | nil => simp [CanPack] at fits
    | cons t ts =>
      rw [List.mapM_cons] at read
      obtain ⟨v,hv,more⟩ := Result.bind_ok read
      obtain ⟨tail,rest,done⟩ := Result.bind_ok more
      cases done
      have head := (seen.slot i)
      obtain ⟨_,same,item⟩ := Fact.shaped head (fits.2 (i,t) (by simp))
      cases Option.some.inj (same.symm.trans (source_slot hv))
      obtain ⟨length,others⟩ := ih ⟨by simpa using fits.1,fun p h => fits.2 p (.tail _ h)⟩ rest
      rename_i length others
      refine .product (by simp [length]) ?_
      intro u x hit
      rcases List.mem_cons.mp hit with first | later
      · cases first; exact item
      · exact others u x later

private theorem Fact.storedBasis {f : Fact} (seen : f.Holds rs args (some x))
    (known : storedBasis rs f = some deps) : Bound args deps x := by
  unfold Composition.storedBasis at known
  split at known
  · rename_i plain_
    cases k : f.kind <;> simp [k] at plain_
    obtain ⟨_,same,typed⟩ := Fact.shaped seen (.inr k)
    cases same
    exact fun _ _ => typed.plain plain_
  · exact Fact.linked seen known

theorem gathered_value {ids : List Nat} (read : ids.mapM (liveAt s) = .ok vs) (hit : v ∈ vs) :
    ∃ i ∈ ids, s[i]! = some v := by
  induction ids generalizing vs with
  | nil => cases read; contradiction
  | cons i ids ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,head,more⟩ := Result.bind_ok read
    obtain ⟨_,tail,done⟩ := Result.bind_ok more
    cases done
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ⟨i,.head _,source_slot head⟩
    · obtain ⟨j,h,same⟩ := ih tail mem
      exact ⟨j,.tail _ h,same⟩

private theorem Matches.attached {ids : List Nat} (seen : Matches rs args a s) (read : ids.mapM (liveAt s) = .ok vs)
    (deps : fieldSources rs a ids = some claims) (valid : Sources args base claims) :
    ∀ x ∈ vs, Attached base x := by
  intro x hit
  obtain ⟨i,hi,same⟩ := gathered_value read hit
  obtain ⟨_,known,basis⟩ := Sources.collected deps valid hi
  exact Fact.storedBasis (same ▸ seen.slot i) known base basis

theorem Matches.unpack (seen : Matches records args a s) (dst : List Nat)
    (shape : Shaped records (.product ts) (.record vs))
    (bound : ∀ deps, basis = some deps → ∀ v ∈ vs, Bound args deps v) :
    Matches records args (unpack records a dst ts basis) ((dst.zip vs).foldl (fun frame (i,v) => frame.set! i (some v)) s) := by
  induction dst generalizing a s ts vs with
  | nil => exact seen
  | cons i dst ih =>
    cases shape with
    | product size each =>
      cases ts <;> cases vs <;> simp only [List.length_cons,List.length_nil,Nat.succ.injEq] at size
      · exact seen
      · contradiction
      · contradiction
      · rename_i t ts v vs
        have head := each t v (.head _)
        exact ih (seen.put i (Fact.related head (fun _ h => bound _ h _ (.head _))))
          (.product size (fun t v h => each t v (.tail _ h))) (fun _ h x m => bound _ h x (.tail _ m))

theorem aggregate_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : aggregate records a typed op = some edges) :
    Handled records args s mem out edges (Ports records a s op) := by
  cases op <;> try contradiction
  case pack dst fields =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨vs,read,done⟩ := Result.bind_ok ran
    cases done
    refine ⟨(seen.clear fields).put dst (Fact.related (seen.packed ‹_› read)
      (fun _ deps _ valid => .records (seen.attached read deps valid))),?_⟩
    rintro ⟨uniq,clean⟩
    exact preserved fun a => a.pack read uniq clean.1 (clean.2 a) (by simp)
  case unpack src fields =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i ts shape
    split at known <;> cases known
    obtain ⟨v,here,ok⟩ := Fact.shaped (seen.slot src) (.inr shape)
    cases ok with
    | product size each =>
      obtain ⟨x,read,done⟩ := Result.bind_ok ran
      cases Option.some.inj ((source_slot read).symm.trans here)
      cases done
      refine ⟨(seen.put src (f := .vacant) rfl).unpack fields (.product size each)
        (fun _ h _ mem _ valid => (Fact.linked (here ▸ seen.slot src) h _ valid).field mem),?_⟩
      rintro ⟨uniq,clean⟩
      exact preserved fun a => a.unpack here (by simp) uniq (by omega)
        (fun i hit => ⟨(clean i hit).1,(clean i hit).2 a⟩)
  case inject dst tag fields =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i tags shape
    cases member : tags[tag.toUInt64.toNat]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    split at known <;> cases known
    obtain ⟨vs,read,done⟩ := Result.bind_ok ran
    cases done
    constructor
    · apply (seen.clear fields).put dst (Fact.related (.choice member (seen.packed ‹_› read)) ?_)
      intro _ deps _ valid
      exact .records (List.forall_mem_cons.mpr ⟨.plain rfl,seen.attached read deps valid⟩)
    rintro ⟨uniq,clean⟩
    exact preserved fun a => a.pack read uniq clean.1 (clean.2 a) (by simp)
  case caseOf src tag fields borrowed =>
    cases borrowed <;> try contradiction
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i tags shape
    cases member : tags[tag]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    split at known <;> cases known
    obtain ⟨v,here,ok⟩ := Fact.shaped (seen.slot src) (.inr shape)
    cases ok with
    | choice alt body =>
      obtain ⟨pair,read,done⟩ := Result.bind_ok ran
      obtain ⟨_,used,rest⟩ := Result.bind_ok read
      rw [liveAt_iff.mpr here] at used
      cases used
      cases rest
      dsimp only at done
      split at done <;> cases done
      · exact .no seen
      · rename_i same
        have eq : _ = tag := beq_iff_eq.mp (by simpa using same)
        rw [eq,member] at alt
        cases alt
        refine ⟨(seen.put src (f := .vacant) rfl).unpack fields body
          (fun _ h _ mem _ valid => (Fact.linked (here ▸ seen.slot src) h _ valid).field (.tail _ mem)),?_⟩
        cases body
        rintro ⟨uniq,clean⟩
        exact preserved fun a => a.unpack here (by simp) uniq (by omega)
          (fun i hit => ⟨(clean i hit).1,(clean i hit).2 a⟩)

end Vive.Core.Reference.FrameOccupancy.Composition
