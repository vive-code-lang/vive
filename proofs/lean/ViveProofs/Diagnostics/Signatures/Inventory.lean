-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin

/-! All declaration positions through binding, including generated adapters and intrinsic slice workers. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core

open SourceRows (All)

inductive IntrinsicSite : String → Prop where
  | exchange : IntrinsicSite "<mutslice.exchange>"
  | swap : IntrinsicSite "<mutslice.swap>"
  | bufferRepeat : IntrinsicSite "<buffer.repeat>"

/-- Generated workers have intrinsic locations. Other declaration sites
    come from a particular submitted signature. -/
inductive OriginSite (sources : List Proc) : String → Prop where
  | original (d : Proc) (mem : d ∈ sources) (where_ : Position d loc) : OriginSite sources loc
  | intrinsic (op : IntrinsicSite loc) : OriginSite sources loc

theorem OriginSite.trace (x : OriginSite middle loc)
    (each : ∀ d ∈ middle, ∀ l, Position d l → OriginSite sources l) : OriginSite sources loc := by
  cases x with
  | original d m was => exact each d m _ was
  | intrinsic op => exact .intrinsic op

theorem OriginSite.widen (x : OriginSite middle loc) (all : middle ⊆ sources) : OriginSite sources loc :=
  x.trace (fun d m _ p => .original d (all m) p)

def Uniform (q : Proc) := All (fun row => row.location = q.location) q.body

theorem Uniform.site (uniform : Uniform d) (h : Position d loc) : loc = d.location := by
  rcases h with eq|⟨i,row,hit,rfl⟩
  · exact eq
  · exact uniform _ (Array.mem_of_getElem? hit)

theorem Uniform.after (prior : Uniform d) (next : Retains d q) : Uniform q := fun row m =>
  (prior.site (next.positions row m).position).trans next.header.2.2.symm

/-- A generated adapter forwards ordinary instructions at a single
    location. A retained body can issue positions throughout its source
    signature, and preserves every fault's lexical payload. -/
inductive Issued (sources imports : List Proc) (worker : Proc) : Prop where
  | adapter (made : NoFaultSite worker) (uniform : Uniform worker)
      (where_ : OriginSite (sources ++ imports) worker.location)
  | retained (parent : Proc) (member : parent ∈ sources) (origin : Retains parent worker)

theorem Issued.site (h : Issued srcs imports w) (pos : Position w loc) : OriginSite (srcs ++ imports) loc := by
  cases h with
  | adapter _ uniform site => rw [uniform.site pos]; exact site
  | retained d m r => exact .original d (List.mem_append_left _ m) (r.position pos)

theorem Issued.original (mem : d ∈ srcs) : Issued srcs imports d := .retained d mem (.refl d)

theorem Issued.after (h : Issued srcs imports a) (r : Retains a b) : Issued srcs imports b := by
  cases h with
  | adapter made uniform site => exact .adapter (made.after r) (uniform.after r) (r.header.2.2 ▸ site)
  | retained d mem kept => exact .retained d mem (kept.trans r)

theorem Issued.linked (h : Issued srcs imports w) : Linked srcs w := by
  cases h with
  | adapter made _ _ => exact .ordinary made
  | retained d mem kept => exact .derived d mem kept

def Inventory (srcs imports outputs : List Proc) := ∀ d ∈ outputs, Issued srcs imports d

theorem Inventory.refl (srcs : List Proc) : Inventory srcs imports srcs := fun _ m => .original m

theorem Inventory.links (h : Inventory srcs deps out) : Links srcs out := fun _ m => (h _ m).linked

theorem Issued.before (current : Issued mid deps w) (prior : Inventory srcs deps mid) : Issued srcs deps w := by
  cases current with
  | retained d m kept => exact (prior d m).after kept
  | adapter made one site =>
    refine .adapter made one (site.trace ?_)
    intro d mem loc pos
    rcases List.mem_append.mp mem with mem|mem
    · exact (prior _ mem).site pos
    · exact .original d (List.mem_append_right _ mem) pos

theorem Inventory.trans (a : Inventory xs i ys) (b : Inventory ys i zs) : Inventory xs i zs :=
  fun d m => (b d m).before a

@[simp] theorem Inventory.empty : Inventory srcs i [] := by simp [Inventory]

@[simp] theorem Inventory.cons : Inventory srcs i (x :: xs) ↔ Issued srcs i x ∧ Inventory srcs i xs := by
  simp [Inventory]

@[simp] theorem Inventory.append : Inventory srcs i (xs ++ ys) ↔ Inventory srcs i xs ∧ Inventory srcs i ys := by
  simp [Inventory,or_imp,forall_and]

/-- Exact row table of a uniform worker. -/
def flat (q : Proc) := q.body.toList.map Line.location = List.replicate q.body.size q.location

theorem flat.uniform (ok : flat q) : Uniform q := by
  intro x m
  have hit : x.location ∈ q.body.toList.map Line.location := List.mem_map.mpr ⟨x,by simpa using m,rfl⟩
  rw [ok] at hit
  exact (List.mem_replicate.mp hit).2

structure Adapter (q : Proc) : Prop where
  wide : wide q
  uniform : Uniform q

theorem Adapter.fixed (many : Signatures.wide q) (same : flat q) : Adapter q := ⟨many,same.uniform⟩

structure Attached (parent proc : Proc) : Prop extends Adapter proc where
  location : proc.location = parent.location

theorem Attached.fixed {parent : Proc} (site : q.location = parent.location) (many : Signatures.wide q) (same : flat q) :
    Attached parent q := ⟨.fixed many same,site⟩

theorem Adapter.issued (h : Adapter q) (at_ : OriginSite (xs ++ deps) q.location) : Issued xs deps q :=
  .adapter (ordinary h.wide) h.uniform at_

end ViveProofs.Diagnostics.Signatures
