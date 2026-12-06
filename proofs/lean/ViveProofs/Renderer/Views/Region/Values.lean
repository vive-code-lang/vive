-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Equivalent
import ViveProofs.Renderer.Views.Region.Sites

/-!
# Recovering a region's inputs from the caller's slots

The logical views come from the actual Core formals. Values and
lengths in the shape and data functions come from the matching C
slots. The occupied input types and the worker's shared prefix
identify every scalar representation and its corresponding view
descriptor, including the backing of a nonempty slice.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Reference.Ambient.Region (Plan PortKind)
open FrameOccupancy.Composition (Shaped)
open IEEE.Ambient (bits wordBits)
open ViveProofs.Arithmetic.Ambient (bits_word)
open C.Views.Region (inputs)

def views (args : Slots) (i : Nat) : ByteView :=
  match args[i]?.join with
  | some (.byteView v) => v
  | _ => default

abbrev given (s : Slots) (c : C.Views.Slots) (m : Memory) :=
  logical (inputs c m.regions) (views s) m

def fieldKind (d : Plan) : PortKind → Ty × Bool
  | .view => (.bytes,true)
  | .edit => (.mutbytes,true)
  | .word => (.word,true)
  | .scalar => (.fp d.p,true)
  | .empty => (if d.typed then .fp d.p else .word,false)

private theorem slot {i : Nat} {k : PortKind} {d : Plan} {q : CheckedProc} (align : d.aligned q) (hit : d.args[i]? = some k) :
    ∃ a, q.decl.args[i]? = some a ∧ (a.ty.byteCarrier,a.live) = fieldKind d k := by
  have eq := congrArg (·[i]?) align.1
  change (q.decl.args.map _)[i]? = (d.args.map (fieldKind d))[i]? at eq
  simp only [List.getElem?_map,hit,Option.map_some] at eq
  exact Option.map_eq_some'.mp eq

private theorem carrierLayout (rs : List Record) (t : Ty) :
    FrameOccupancy.Composition.layout rs t.byteCarrier = FrameOccupancy.Composition.layout rs t := by
  cases t <;> try rfl
  case packedBytes w fmt => cases w <;> rfl

theorem encoded (v : IEEE.Raw p) : v.toNat.toUInt64 = wordBits v := by
  apply UInt64.toNat_inj.mp
  simp [wordBits]

variable {d : Plan} {q : CheckedProc} {s : Slots} {c : C.Views.Slots} {m : Memory} {records : List Record}
variable (align : d.aligned q) (args : FrameOccupancy.Composition.Inputs records q.decl s)
  (shared : Projection.Shared q.decl.args.length m (entrySlots q s) c)
include align args shared

private theorem each {i : Nat} {k : PortKind} (hit : d.args[i]? = some k) :
    s[i]? = some ((k.tag i).eval (d.start (given s c m))) ∧
      (k = .view ∨ k = .edit → c[i]? = some (some (.view ((inputs c m.regions).views i))) ∧
        Encodes ((inputs c m.regions).views i) (views s i) ∧ Backed m (views s i)) := by
  obtain ⟨a,at_,pair⟩ := slot align hit
  have ty := congrArg Prod.fst pair
  have live := congrArg Prod.snd pair
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  have within : i < s.size := by rwa [args.arity]
  have entry : (entrySlots q s)[i]? = s[i]? := Array.getElem?_append_left within
  have carried {x} (h : s[i]! = some x) :
      s[i]? = some (some x) ∧ ∃ y, c[i]? = some (some y) ∧ Holds m x y := by
    rw [getElem!_pos s i within] at h
    have cell : s[i]? = some (some x) := by simp [within,h]
    exact ⟨cell,shared.has bound (entry.trans cell)⟩
  cases k with
  | empty =>
    have vac := args.present i a at_
    change a.live = false at live
    simp [live,within] at vac
    refine ⟨?_,by simp⟩
    simp [within,vac,PortKind.tag,Reference.Ambient.Region.Atom.eval]
  | view | edit =>
    simp only [fieldKind] at ty
    obtain ⟨v,source⟩ := args.views i a at_ live (by rw [← Ty.carrier_isByteView,ty];rfl)
    obtain ⟨read,_,physical,held⟩ := carried source
    cases held with
    | view rep live =>
      have same : views s i = v := by simp [views,read]
      refine ⟨?_,?_⟩
      · change s[i]? = some (some (.byteView (views s i)))
        rw [same,read]
      · intro _
        simp only [same,inputs,C.Views.readView,physical,Option.getD_some]
        exact ⟨True.intro,rep,live⟩
  | word =>
    change a.ty.byteCarrier = .word at ty
    obtain ⟨v,source,fit⟩ := args.stored i a at_ live
    rw [← carrierLayout records a.ty,ty] at fit
    cases fit
    obtain ⟨read,_,physical,held⟩ := carried source
    cases held
    refine ⟨?_,by simp⟩
    change s[i]? = some (some (.word ((inputs c m.regions).values i)))
    simp [inputs,C.Views.readWord,physical,read]
  | scalar =>
    change a.ty.byteCarrier = .fp d.p at ty
    obtain ⟨v,source,fit⟩ := args.stored i a at_ live
    rw [← carrierLayout records a.ty,ty] at fit
    cases fit
    obtain ⟨read,_,physical,held⟩ := carried source
    cases held
    refine ⟨?_,by simp⟩
    change s[i]? = some (some (.fp d.p (bits d.p ((inputs c m.regions).values i))))
    simp only [inputs,C.Views.readWord,physical,Option.getD_some,read,encoded,bits_word]

theorem received_args : s = d.arguments (given s c m) := by
  have len : s.size = d.args.length := args.arity.trans (ViveProofs.Arithmetic.Ambient.Region.arity align).symm
  apply Array.ext_getElem?
  intro i
  by_cases h : i < d.args.length
  · have fact := getElem?_pos d.args i h
    exact (each align args shared fact).1.trans (ViveProofs.Arithmetic.Ambient.Region.argument fact).symm
  · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp;omega)]

theorem descriptors (hit : d.args[i]? = some .view) :
    Encodes ((inputs c m.regions).views i) (views s i) ∧ Backed m (views s i) := ((each align args shared hit).2 (.inl rfl)).2

theorem target_descriptor (hit : d.args[i]? = some .edit) :
    c[i]? = some (some (.view ((inputs c m.regions).views i))) ∧
      Encodes ((inputs c m.regions).views i) (views s i) ∧ Backed m (views s i) := (each align args shared hit).2 (.inr rfl)

end ViveProofs.Renderer.Views.Region
