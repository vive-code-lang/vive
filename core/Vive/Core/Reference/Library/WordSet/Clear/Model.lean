-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Clear.Sweep
import Vive.Core.Reference.Library.WordSet.Directory.Operations
import Vive.Core.Reference.Library.WordSet.Lookup

/-! Clearing releases every resident while retaining both
    allocations. Zeroing bucket heads discards the directory
    paths; subsequent insertions overwrite stale next links. -/
namespace Vive.Core.Reference.Library.WordSet.Clear

open Adapter
open WordDeque (Image)
def step (d : Directory) (n : Nat) : Directory :=
  {d with links := fun p => match p with
    | .head (some b) => if b<n then 0 else d.links p
    | _ => d.links p}
def reset (d : Directory) : Directory :=
  {d with links := fun p => match p with | .head _ => 0 | _ => d.links p}
def table (t : Table) : Table := ⟨⟨reset t.dir,fun _ => []⟩,[]⟩
theorem valid (t : Table) (h : t.Valid) : (table t).Valid :=
  ⟨h.fits,Nat.zero_le _,List.nodup_nil,⟨fun _ _ => by simp [table,placeAt],fun _ => List.nodup_nil,fun _ => .nil rfl⟩⟩
def args (t : Table) := #[some t.owner,none,none]
def output (t : Table) := #[some (table t).owner,word 0,word 0]
def spec (r : Request) : Call := ⟨args r.t,r.mem,r.policy,r.t.cap,true,output r.t,r.mem⟩

theorem empty_heads (t : Table) (h : t.Valid) (e : t.len=0) (b : Nat) : t.links (start b)=0 := by
  have xs : t.items=[] := List.length_eq_zero_iff.mp e
  have path : t.path (some b)=[] := List.eq_nil_iff_forall_not_mem.mpr (fun i mem => by
    have elem : t.get i∈t.items := (resident _).mpr ⟨i,h.stored mem⟩
    rw [xs] at elem; contradiction)
  have walk : Walk t.links (start b) (t.path (some b)) := h.paths.walk _
  rw [walk.head,path]; rfl

private theorem agree (d : Directory) (u v : Links) (h : ∀ i<words d.cap, u (addr d.cap i)=v (addr d.cap i)) :
    ({d with links := u} : Directory).owner=({d with links := v} : Directory).owner := by
  simp only [Directory.owner,Directory.cells]
  congr 2; funext i; exact h _ i.isLt
theorem finished (d : Directory) : (step d (dirs d.cap)).owner = (reset d).owner := by
  apply agree d
  intro i _
  by_cases lt : i < dirs d.cap <;> simp [addr,lt,start]
theorem initial (d : Directory) : step d 0=d := by
  obtain ⟨c,id,links⟩ := d
  unfold step; congr 1; funext p
  cases p with
  | head b => cases b <;> simp
  | link => rfl
theorem advance (d : Directory) (n : Nat) : (step d n).set (start n) 0 = step d (n+1) := by
  unfold step Directory.set; congr 1; funext p
  cases p with
  | head b =>
    cases b with
    | none => simp [write,start]
    | some i =>
      by_cases same : i=n
      · simp [write,start,same]
      · have v : (i<n+1) = (i<n) := propext (by omega)
        simp only [write,start,Addr.head.injEq,Option.some.injEq,same,↓reduceIte,v]
  | link i => simp [write,start]

theorem skipped (t : Table) (h : t.Valid) (e : t.len=0) :
    t.row.storage=(Image.empty t.cap).storage ∧ t.dir.owner=(reset t.dir).owner := by
  constructor
  · apply Image.congr_storage (s:=t.row) (t:=Image.empty t.cap) rfl e
    intro i _
    change t.slots[i]?.join=none
    cases a : t.slots[i]? with
    | none => rfl
    | some w => cases w with
      | none => rfl
      | some w =>
        have eq : t.items=[] := List.length_eq_zero_iff.mp e
        have mem : w∈t.items := (resident _).mpr ⟨_,a⟩
        rw [eq] at mem; contradiction
  · apply agree t.dir
    intro i _
    by_cases lt : i<dirs t.dir.cap
    · simp only [addr,if_pos lt,start]; exact empty_heads t h e i
    · simp [addr,lt]

end Vive.Core.Reference.Library.WordSet.Clear
