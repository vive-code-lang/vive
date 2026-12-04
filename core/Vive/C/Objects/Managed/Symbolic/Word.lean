-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Through
import Vive.C.Storage.Word

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)
open Storage (Ty Value)
open Storage.Word

def place (i n : Nat) : Location := ⟨.u64,.whole (.automatic i n .u64) 8,false⟩

theorem admissible (ts : Types) : ts.allows .u64 0 .u64 := by rfl

theorem unpackWord (ts : Types) (v : UInt64) : Datum.unpack ts .u64 (representation v) = some (.word v) := by
  simp [Datum.unpack,Storage.Word.read,Value.asWord,Value.word,Value.asNumber,Core.intWord]
  change UInt64.ofNat (((v.toNat : Int) % (2^64)).toNat) = v
  rw [fits]
  simp

theorem site {data : Data} (h : Objects.object w ts i n .u64 = some data) (len : data.size = 8) :
    Objects.locate w ts (place i n) = some (⟨.u64,0,0,data⟩,8) := by
  have ok : (place i n).addr.access shape = true := by rfl
  simp only [Objects.locate,show (place i n).ty = .u64 from rfl,shape_eq,ok]
  simp [place,Storage.Address.whole,Objects.element,shape,guard,h,admissible,len]
  rfl

theorem liveWord {i n : Nat} (valid : 0 < n) (tag : w.life[i]? = some n) (src : w.cells[i]? = some (some (.word v))) :
    Objects.object w ts i n .u64 = some (representation v) := by
  simp [Objects.object,valid,tag,src,Datum.pack,Storage.Word.write,guard]

theorem vacant {i n : Nat} (valid : 0 < n) (tag : w.life[i]? = some n) (src : w.cells[i]? = some none) :
    Objects.object w ts i n .u64 = some (Storage.blank 8) := by
  simp [Objects.object,valid,tag,src,Storage.Word.size,guard]

theorem readWord {i n : Nat} (valid : 0 < n) (tag : w.life[i]? = some n) (src : w.cells[i]? = some (some (.word v))) :
    Objects.load ts w (place i n) = some (.word v) := by
  have h := site (liveWord (ts:=ts) valid tag src) (Storage.Word.length v)
  have full : (representation v).extract 0 8 = representation v := by
    rw [←Storage.Word.length v]
    simp
  simp [Objects.load,Objects.bytes,h,full,show (place i n).ty = .u64 from rfl,Storage.Word.read]

theorem writeWord {data : Data} (h : Objects.object w ts i n .u64 = some data) (len : data.size = 8) :
    Objects.store ts w (place i n) (.word v) = some {w with cells := w.cells.set! i (some (.word v))} := by
  have loc := site h len
  have changed : Storage.patch data 0 (representation v) = some (representation v) := by
    simp [Storage.patch,guard,Storage.Word.length,len]
  simp only [Objects.store,Objects.overwrite,show (place i n).ty = .u64 from rfl,Storage.Word.write,loc]
  simp [place,Storage.Address.whole,guard,Storage.Word.length,changed,Objects.put,unpackWord]

structure Home where
  cell : Nat
  life : Nat

def Home.loc (p : Home) := place p.cell p.life

def home? (w : World) (l : Location) : Option Home := do
  let .automatic i life _ := l.addr.base | none
  guard (l == place i life && 0 < life && w.life[i]? == some life)
  return ⟨i,life⟩

theorem home_live (h : home? w l = some p) : l = p.loc ∧ 0 < p.life ∧ w.life[p.cell]? = some p.life := by
  unfold home? at h
  split at h
  · simp [guard] at h
    split at h <;> try contradiction
    cases h
    rename_i h
    exact ⟨h.1.1,h.1.2,h.2⟩
  · contradiction

def input (w : World) (loc : Location) : Option Nat := do
  let p ← home? w loc
  let some (.parameter k) ← w.cells[p.cell]? | none
  return k

theorem instance_read (h : input w l = some k) :
    ∃ p : Home, l = p.loc ∧ Objects.load ts (fill e w) l = some (.word (e k)) := by
  obtain ⟨p,home,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨v,got,mark⟩ := Option.bind_eq_some.mp h
  obtain ⟨rfl,live,tag⟩ := home_live home
  refine ⟨p,rfl,readWord (w:=fill e w) live tag ?_⟩
  split at mark <;> try contradiction
  cases mark
  simp [fill,Symbolic.read,got,materialize]

def writableCell : Option Datum → Bool
  | none | some (.parameter _) | some (.word _) => true
  | _ => false

def placeInput (w : World) (loc : Location) (k : Nat) : Option World := do
  let p ← home? w loc
  guard (writableCell (← w.cells[p.cell]?))
  return {w with cells := w.cells.set! p.cell (some (.parameter k))}

theorem instance_write (h : placeInput w l k = some out) :
    ∃ p : Home, l = p.loc ∧ Objects.store ts (fill e w) l (.word (e k)) = some (fill e out) := by
  obtain ⟨p,home,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨v,got,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,ok,eqn⟩ := Option.bind_eq_some.mp h
  cases eqn
  obtain ⟨rfl,live,tag⟩ := home_live home
  have atCell : (fill e w).cells[p.cell]? = some (v.map (materialize e)) := by simp [fill,Symbolic.read,got]
  have data : ∃ d : Data, Objects.object (fill e w) ts p.cell p.life .u64 = some d ∧ d.size = 8 := by
    cases v with
    | none => exact ⟨_,vacant live tag atCell,by simp [Storage.blank]⟩
    | some v =>
      cases v <;> try contradiction
      all_goals exact ⟨_,liveWord live tag atCell,Storage.Word.length _⟩
  obtain ⟨d,old,width_⟩ := data
  refine ⟨p,rfl,?_⟩
  rw [Home.loc,writeWord old width_]
  simp only [fill,update,Option.map,materialize]

end Vive.C.Objects.Managed.Symbolic
