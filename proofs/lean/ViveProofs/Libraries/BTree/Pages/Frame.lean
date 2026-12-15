-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Live

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

def Kept (w u : Indices) (a : Nat) :=
  ∀ i, a ≤ i → i < a+20 → u.map i = w.map i

/-- A page edit may overwrite inactive cells. All other aligned
    pages, including the free list, keep their entire contents. -/
structure Changed (w u : Indices) (pages : List Nat) extends Indices.Same w u where
  kept : ∀ a, Extent w a → a ∉ pages → Kept w u a

def Clear (pages dirty : List Nat) := ∀ a, a ∈ pages → a ∉ dirty

namespace Changed

theorem refl : Changed w w pages := ⟨.refl _,fun _ _ _ _ _ _ => rfl⟩

theorem enlarge (e : Changed w u xs) (sub : ∀ a, a ∈ xs → a ∈ ys) : Changed w u ys :=
  ⟨e.toSame,fun a addr miss => e.kept a addr (fun yes => miss (sub a yes))⟩

theorem trans (e : Changed w u xs) (f : Changed u v xs) : Changed w v xs :=
  ⟨e.toSame.trans f.toSame,fun a addr miss i lo hi =>
    (f.kept a (addr.moved e.toSame) miss i lo hi).trans (e.kept a addr miss i lo hi)⟩

theorem page (s : Indices.Same w u) (area : Extent w a) (mem : a ∈ xs)
    (outside : ∀ i, i < a ∨ a+20 ≤ i → u.map i = w.map i) : Changed w u xs := by
  refine ⟨s,fun b addr miss i lo hi => ?_⟩
  have ne : b ≠ a := fun e => miss (e ▸ mem)
  have sep := addr.apart area ne
  unfold Apart at sep
  exact outside i (by omega)

theorem write (area : Extent w a) (mem : a ∈ xs) (lo : a ≤ i) (hi : i < a+20) :
    Changed w (w.write i val) xs :=
  page ⟨rfl,Indices.size_write⟩ area mem fun _ far => w.kept (by omega)

theorem move (g : Moved w u src dst n off edges) (area : Extent w a) (mem : a ∈ xs)
    (lo : a ≤ dst) (keys : dst+1+n ≤ a+20) (kids : dst+off+edges ≤ a+20) : Changed w u xs :=
  page g.same area mem fun i far => g.kept (by omega) (by omega)

end Changed

theorem Header.moved (x : Header w a h n) (e : Changed w u xs) (miss : a ∉ xs) : Header u a h n := by
  have keep := e.kept a x.toExtent miss
  exact ⟨x.toExtent.moved e.toSame,x.bound,(keep a (by omega) (by omega)).trans x.count,
    fun h => (keep _ (by omega) (by omega)).trans (x.marker h)⟩

theorem Read.page (x : Read w a h r) (hdr : Header w a h r.count) (e : Changed w u xs) (miss : a ∉ xs) :
    Read u a h r := by
  have keep := e.kept a hdr.toExtent miss
  have bound := hdr.bound
  exact x.moved (fun i lo => keep _ (by omega) (by omega)) (fun i lo _ => keep _ (by omega) (by omega))

theorem Live.moved (x : Live w h t) (e : Changed w u xs) (ok : Clear t.pages xs) : Live u h t := by
  induction x with
  | gap => exact .gap
  | @node a h r hdr read filled kids ih =>
    have miss : a ∉ xs := ok a List.mem_cons_self
    have safe (i : Nat) : Clear (r.child i).pages xs :=
      fun b here => ok b (List.mem_cons_of_mem _ (r.member i here))
    refine .node (hdr.moved e miss) (read.page hdr e miss) ?_ (fun i lo => ih i lo (safe i))
    intro i lo on
    obtain ⟨addr,mem⟩ := (kids i lo).addr on
    rw [e.kept _ addr (safe i _ mem) _ (by omega) (by omega)]
    exact filled i lo on

theorem Ready.moved (x : Ready w h t) (e : Changed w u xs) (ok : Clear t.pages xs) : Ready u h t := by
  refine ⟨x.1.moved e ok,fun on => ?_⟩
  obtain ⟨addr,mem⟩ := x.1.addr on
  rw [e.kept _ addr (ok _ mem) _ (by omega) (by omega)]
  exact x.2 on

theorem Family.moved (x : Family w h r) (e : Changed w u xs) (ok : Clear r.pages xs) : Family u h r :=
  fun i lo => (x i lo).moved e fun a mem => ok a (r.member i mem)

end ViveProofs.Libraries.BTree.Pages
