-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Memory

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

abbrev Env := Nat → UInt64

def materialize (e : Env) : Datum → Datum
  | .parameter i => .word (e i)
  | x => x

def cells (e : Env) (xs : Array (Option Datum)) := xs.map (Option.map (materialize e))

def fill (e : Env) (w : World) := {w with cells := cells e w.cells}

theorem width : (cells e xs).size = xs.size := by simp [cells]

theorem read {i : Nat} : (cells e xs)[i]? = xs[i]?.map (Option.map (materialize e)) := by
  simp [cells]

theorem update (v : Option Datum) : cells e (xs.set! i v) = (cells e xs).set! i (v.map (materialize e)) := by
  simp [cells]

theorem type : (materialize e d).hasType t = d.hasType t := by
  cases d <;> simp [materialize]
  cases t <;> rfl

theorem represents (h : Datum.pack ts d ty = some bits) : materialize e d = d := by
  cases d <;> first | rfl | cases h

theorem unpacked : materialize e ((Datum.unpack ts ty bits).getD (.stored ty bits)) =
    (Datum.unpack ts ty bits).getD (.stored ty bits) := by
  simp only [Datum.unpack]
  by_cases a : (ty == .u64) = true
  · simp only [a,↓reduceIte]
    cases Storage.decode ts ty bits with
    | none => rfl
    | some x => cases h : x.asWord <;> simp [h,materialize]
  by_cases b : (ty == .named "vv_owner") = true
  · simp only [a,b,↓reduceIte]
    cases Storage.decode ts ty bits with
    | none => rfl
    | some x => cases h : Handle.unpack ts x <;> simp [h,materialize]
  simp [a,b,materialize]

theorem object (h : Objects.object w ts i life ty = some bits) : Objects.object (fill e w) ts i life ty = some bits := by
  unfold Objects.object at h ⊢
  obtain ⟨u,ok,next⟩ := Option.bind_eq_some.mp h
  obtain ⟨v,got,yes⟩ := Option.bind_eq_some.mp next
  refine Option.bind_eq_some.mpr ⟨u,ok,?_⟩
  have same : (fill e w).cells[i]? = some v := by
    rw [fill,read,got]
    cases v with
    | none => rfl
    | some x =>
      change (Datum.pack ts x ty).bind some = _ at yes
      rw [Option.bind_some] at yes
      simp [represents (e:=e) yes]
  exact Option.bind_eq_some.mpr ⟨v,same,yes⟩

theorem element (h : Objects.element w ts addr = some data) : Objects.element (fill e w) ts addr = some data := by
  unfold Objects.element at h ⊢
  cases e_ : addr.base <;> simp only [e_] at h <;> try exact h
  obtain ⟨x,go,next⟩ := Option.bind_eq_some.mp h
  exact Option.bind_eq_some.mpr ⟨x,object go,next⟩

theorem located (h : locate w ts l = some data) : locate (fill e w) ts l = some data := by
  obtain ⟨t,layout,next⟩ := Option.bind_eq_some.mp h
  obtain ⟨u,ok,next⟩ := Option.bind_eq_some.mp next
  obtain ⟨x,site,next⟩ := Option.bind_eq_some.mp next
  exact Option.bind_eq_some.mpr ⟨t,layout,Option.bind_eq_some.mpr ⟨u,ok,Option.bind_eq_some.mpr ⟨x,element site,next⟩⟩⟩

theorem bytes (h : Objects.bytes ts w l = some bits) : Objects.bytes ts (fill e w) l = some bits := by
  obtain ⟨x,go,next⟩ := Option.bind_eq_some.mp h
  exact Option.bind_eq_some.mpr ⟨x,located go,next⟩

theorem loaded (h : Objects.load ts w l = some value) : Objects.load ts (fill e w) l = some value := by
  obtain ⟨x,go,next⟩ := Option.bind_eq_some.mp h
  exact Option.bind_eq_some.mpr ⟨x,bytes go,next⟩

theorem put (h : Objects.put w ts b i data = some out) :
    Objects.put (fill e w) ts b i data = some (fill e out) := by
  cases b <;> simp only [Objects.put] at h ⊢
  case automatic => cases h; simp only [fill,update,Option.map,unpacked]; rfl
  case elements =>
    obtain ⟨r,go,next⟩ := Option.bind_eq_some.mp h
    cases next
    exact Option.bind_eq_some.mpr ⟨r,go,rfl⟩
  case owned =>
    obtain ⟨r,go,next⟩ := Option.bind_eq_some.mp h
    obtain ⟨x,ok,next⟩ := Option.bind_eq_some.mp next
    obtain ⟨v,word,next⟩ := Option.bind_eq_some.mp next
    cases next
    exact Option.bind_eq_some.mpr ⟨r,go,Option.bind_eq_some.mpr ⟨x,ok,Option.bind_eq_some.mpr ⟨v,word,rfl⟩⟩⟩
  all_goals cases h

theorem patch (h : Objects.overwrite ts w l bits = some out) : Objects.overwrite ts (fill e w) l bits = some (fill e out) := by
  obtain ⟨u,ok,next⟩ := Option.bind_eq_some.mp h
  obtain ⟨⟨p,n⟩,where_,next⟩ := Option.bind_eq_some.mp next
  obtain ⟨v,valid,next⟩ := Option.bind_eq_some.mp next
  obtain ⟨bs,written,next⟩ := Option.bind_eq_some.mp next
  exact Option.bind_eq_some.mpr ⟨u,ok,Option.bind_eq_some.mpr ⟨_,located where_,
    Option.bind_eq_some.mpr ⟨v,valid,Option.bind_eq_some.mpr ⟨bs,written,put next⟩⟩⟩⟩

theorem stored (h : Objects.store ts w l value = some out) : Objects.store ts (fill e w) l value = some (fill e out) := by
  obtain ⟨bs,enc,next⟩ := Option.bind_eq_some.mp h
  exact Option.bind_eq_some.mpr ⟨bs,enc,patch next⟩

end Vive.C.Objects.Managed.Symbolic
