-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Frames
import ViveProofs.Ownership.Termination.Propagation.Scalar

/-!
# Preserving the shape of records and their projections

Packing records takes the fields in source order.
Unpacking uses the reference machine's positional zip,
including the possible empty tail. Projection follows
borrowed roots and nested fields.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def Together : List Fact → List Value → Prop
  | [],[] => True
  | p :: ps,v :: vs => Holds p (some v) ∧ Together ps vs
  | _,_ => False

theorem Together.length (h : Together ps vs) : ps.length = vs.length := by
  induction ps generalizing vs <;> cases vs <;> try contradiction
  case nil.nil => rfl
  case cons.cons p ps ih v vs => simpa using ih h.2

theorem Together.index (h : Together ps vs) (i : Nat) : Holds ps[i]! vs[i]? := by
  induction ps generalizing vs i <;> cases vs <;> try contradiction
  case nil.nil => simp [getElem!_def]; exact .any
  case cons.cons p ps ih v vs =>
    cases i
    · exact h.1
    · simpa [getElem!_def] using ih h.2 _

theorem together_of (len : ps.length = vs.length) (all : ∀ i : Nat, Holds ps[i]! vs[i]?) : Together ps vs := by
  induction ps generalizing vs <;> cases vs <;> try contradiction
  case nil.nil => trivial
  case cons.cons p ps ih v vs =>
    exact ⟨all 0,ih (by simpa using len) (fun i => by simpa [getElem!_def] using all (i+1))⟩

theorem Together.fits (h : Together ps vs) : Fits ps.toArray (fields vs) := by
  apply Fits.of_each (by simpa [fields] using h.length)
  intro i bound
  have len : i < vs.length := by simpa [←h.length] using bound
  simpa [fields,getElem!_def,len] using h.index i

theorem Fits.contents (h : Fits ps (fields vs)) : Together ps.toList vs := by
  apply together_of (by simpa [fields] using h.size)
  intro i
  have := h.at_ i
  simp only [getElem!_def,fields,Array.getElem?_map,List.getElem?_toArray,Array.getElem?_toList] at *
  cases e : vs[i]? <;> simpa [e] using this

theorem gather {ids : List Nat} (hit : ids.mapM (liveAt slots) = .ok vs) (fit : Fits s slots) :
    Together (ids.map (s[·]!)) vs := by
  induction ids generalizing vs with
  | nil => cases hit; trivial
  | cons i ids ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨v,head,hit⟩ := Result.bind_ok hit
    obtain ⟨xs,tail,hit⟩ := Result.bind_ok hit
    cases Except.ok.inj hit
    exact ⟨fit.read head,ih tail⟩

def publish (s : Store) (xs : List Nat) (ps : List Fact) := (xs.zip ps).foldl (fun (s : Store) (i,p) => s.set! i p) s

theorem Fits.publish (fit : Fits s t) (h : Together ps vs) (xs : List Nat) :
    Fits (Propagation.publish s xs ps) ((xs.zip vs).foldl (fun (s : Slots) (i,v) => s.set! i (some v)) t) := by
  induction xs generalizing s t ps vs with
  | nil => exact fit
  | cons i xs ih =>
    cases ps <;> cases vs <;> try contradiction
    case nil.nil => simpa [Propagation.publish] using fit
    case cons.cons => exact ih (fit.set h.1 i) h.2

def record (ps : List Fact) := Fact.group .record ps.toArray
def reference (p : Fact) := Fact.group .reference #[p]
def target (p : Fact) := select p .reference 0

theorem Holds.reference (h : Holds f (some v)) : Holds (Propagation.reference f) (some (.reference v)) :=
  (Together.fits (ps := [f]) (vs := [v]) ⟨h,True.intro⟩).group rfl

theorem Holds.target (h : Holds f (some (.reference v))) : Holds (Propagation.target f) (some v) :=
  h.select rfl 0

def field (f : Fact) (i : Nat) := select f .record i

theorem Holds.field (h : Holds p (some (.record vs))) (found : vs[i]? = some v) : Holds (Propagation.field p i) (some v) := by
  simpa [Propagation.field,fields,getElem!_def,found] using h.select rfl i

def place (s : Store) (i : Nat) (path : PlacePath) :=
  path.fieldsRev.reverse.foldl field (if path.indirect then target s[i]! else s[i]!)

theorem Holds.path (root : Holds p (some v)) (seen : readFields v xs = .ok w) :
    Holds (xs.foldl Propagation.field p) (some w) := by
  induction xs generalizing v p with
  | nil => cases seen; exact root
  | cons i xs ih =>
    obtain ⟨v',h,r⟩ := Result.bind_ok seen
    cases v <;> try contradiction
    rename_i fs
    cases eq : fs[i]? <;> simp [eq] at h
    cases h
    exact ih (root.field eq) r

theorem Fits.place (fit : Fits s t) (hit : readPlace t i path = .ok v) : Holds (Propagation.place s i path) (some v) := by
  obtain ⟨x,root,h⟩ := Result.bind_ok hit
  apply Holds.path _ h
  obtain ⟨w,live,ok⟩ := Result.bind_ok root
  have seen := fit.read live
  cases k : path.indirect <;> simp [k] at ok ⊢
  · cases ok; exact seen
  · cases w <;> cases ok; exact seen.target

end ViveProofs.Ownership.Termination.Propagation
