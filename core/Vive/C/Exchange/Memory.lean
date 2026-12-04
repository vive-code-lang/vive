-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Address

/-! Execute the temporary, first store and second store at their parsed
addresses. Every read requires an initialized leaf. The location of
every modified leaf is explicit in the frame condition. -/
namespace Vive.C.Exchange
open Compaction.Rearrange (Leaf Path)
abbrev Heap (β : Type) := Address → Option β

def Heap.put (h : Heap β) (a : Address) (v : β) : Heap β := fun p => if p = a then some v else h p

def Assignment.apply (s : WordStore) (h : Heap β) (x : Assignment) : Option (Heap β) := do
  let left ← x.left.address s
  let old ← h left
  let right ← x.right.address s
  let value ← h right
  return (h.put left value).put right old

def perform (s : WordStore) (h : Heap β) (ops : List Assignment) := ops.foldlM (Assignment.apply s) h

def cross {α : Type} [DecidableEq α] (i j k : α) := if k = j then i else if k = i then j else k

def portSwap (t : Ports) (i j : Key) (h : Heap β) (p : Path) : Heap β :=
  h ∘ cross (t.leaf i p) (t.leaf j p)

def Ports.sweep (t : Ports) (ps : List Path) (i j : Key) (h : Heap β) := ps.foldl (portSwap t i j) h

theorem portSwap_at (t : Ports) (i j k : Key) (p q : Path) (h : Heap β) :
    portSwap t i j h p (t.leaf k q) = h (t.leaf (if q = p then cross i j k else k) q) := by
  simp only [portSwap,Function.comp_apply,cross,Ports.same]
  by_cases same : q=p
  · subst p
    by_cases a : k=j
    · simp [a]
    · by_cases b : k=i <;> simp_all
  · simp [same]

theorem Ports.sweep_at (t : Ports) (ps : List Path) (once : ps.Nodup) (i j k : Key) (q : Path) (h : Heap β) :
    t.sweep ps i j h (t.leaf k q) = h (t.leaf (if q ∈ ps then cross i j k else k) q) := by
  induction ps generalizing h with
  | nil => simp [sweep]
  | cons p ps ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp once
    change t.sweep ps i j (portSwap t i j h p) _ = _
    rw [ih nodup,portSwap_at]
    by_cases eq : q=p
    · simp [eq,fresh]
    · simp [eq]

def Within (t : Ports) (ps : List Path) (affected : Key → Prop) (h g : Heap β) :=
  ∀ loc, (∀ k, affected k → ∀ p ∈ ps, loc ≠ t.leaf k p) → g loc = h loc

theorem Within.trans (a : Within t ps set_ h g) (b : Within t ps set_ g next) : Within t ps set_ h next :=
  fun loc away => (b loc away).trans (a loc away)

theorem Ports.sweep_within (t : Ports) {affected : Key → Prop} (a : affected i) (b : affected j) (ps : List Path) (h : Heap β) :
    Within t ps affected h (t.sweep ps i j h) := by
  intro loc away
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    change t.sweep ps i j (portSwap t i j h p) loc = _
    rw [ih _ (fun k ok q has => away k ok q (List.mem_cons_of_mem _ has))]
    simp [portSwap,cross,away i a p (by simp),away j b p (by simp)]

def Initialized (t : Ports) (paths : List Path) (h : Heap β) (k : Key) :=
  ∀ p ∈ paths, (h (t.leaf k p)).isSome

theorem Initialized.rest (init : Initialized t (p::ps) h k) (fresh : p ∉ ps) :
    Initialized t ps (portSwap t i j h p) k := by
  intro q ok
  have ne : q ≠ p := fun eq => fresh (eq ▸ ok)
  rw [portSwap_at,if_neg ne]
  exact init q (List.mem_cons_of_mem _ ok)

private theorem emits (a : Points t s u i) (b : Points t s v j)
    (left : (h (t.leaf i f.path)).isSome) (right : (h (t.leaf j f.path)).isSome) :
    Assignment.apply s h (assignment u v f) = some (portSwap t i j h f.path) := by
  have a' : (u.extend f.path).address s = some (t.leaf i f.path) := Home.address_extend a _
  have b' : (v.extend f.path).address s = some (t.leaf j f.path) := Home.address_extend b _
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp left
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp right
  simp only [Assignment.apply,assignment,a',b',hx,hy,bind,pure,Option.bind]
  congr 1
  funext loc
  simp only [Heap.put,portSwap,Function.comp_apply,cross]
  by_cases eq : loc = t.leaf i f.path <;> by_cases other : loc = t.leaf j f.path <;> simp_all

/-- With a complete layout, reading every declared leaf of the
result is equivalent to transferring the entire typed resident. -/
theorem perform_valid (a : Points t s u i) (b : Points t s v j) (ops : List Leaf)
    (once : (ops.map Leaf.path).Nodup)
    (left : Initialized t (ops.map Leaf.path) h i) (right : Initialized t (ops.map Leaf.path) h j) :
    perform s h (ops.map (assignment u v)) = some (t.sweep (ops.map Leaf.path) i j h) := by
  induction ops generalizing h with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp once
    have first := emits (f := f) a b (left f.path (by simp)) (right f.path (by simp))
    simp only [perform,List.map_cons,List.foldlM_cons,first]
    exact ih unique (left.rest fresh) (right.rest fresh)

end Vive.C.Exchange
