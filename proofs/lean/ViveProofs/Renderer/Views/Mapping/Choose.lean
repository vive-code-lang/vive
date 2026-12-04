-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Extract

/-! Evaluate the conditional path on the actual named caller
    word. The chosen kernel is specialized only after its guard
    has been established. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
variable {find : Program.Resolver} {w : Worker} {p : Plan} {j : Job} {s : Slots}
variable (c : Check find w p) (a : Inputs w s p j)

def fires (f : Faster) (cap : Option UInt64) := !f.guardWord.isSome || cap.any f.op.test

include a in
private theorem enabled_ (h : C.Views.Mapping.sameGuard f p) :
    f.enabled w.vars s = some (fires f j.cap) := by
  obtain x|x := h
  · simp [Faster.enabled,fires,x]
  · have v := a.captured
    cases e : p.binding.captured with
    | none => simp [Faster.enabled,fires,x,e]
    | some pair =>
      obtain ⟨tmp,var⟩ := pair
      simp only [Binding.value,e] at v
      obtain ⟨y,read,eq⟩ := Option.map_eq_some'.mp v
      simp [Faster.enabled,fires,x,e,read,←eq]

def resultWord (op : Shortcut) (cap : Option UInt64) (x : UInt64) :=
  match op with
  | .lane .. => pickByte x (cap.getD 0)
  | _ => x

def Computes (f : Method find w p) (op : Shortcut) (cap : Option UInt64) :=
  ∀ x, f.apply x cap = ⟨(f.apply 0 cap).steps,some (unedited (resultWord op cap x) cap)⟩

theorem boundWord {op : Shortcut} (input : x ≤ p.source.maxValue) : resultWord op cap x ≤ op.max p := by
  cases op <;> first | exact input | exact Core.Reference.Library.Bytes.byte_fits _

def LaneGate (op : Shortcut) (cap : Option UInt64) :=
  ∀ n rev, op = .lane n rev → ∃ y, cap = some y ∧ op.test y

private theorem gate {method : Method find w p} (ok : implements f method) (selected : fires f cap) : LaneGate f.op cap := by
  intro n rev eq
  simp only [implements,eq] at ok
  cases cap <;> simp_all [fires]

private theorem zeroWord (goal : ∀ y, f.op.test y = (y == 0)) (used : fires f cap) (yes : f.guardWord.isSome) : cap = some 0 := by
  cases cap <;> simp_all [fires]

private theorem computes {method : Method find w p} (ok : implements f method) (selected : fires f cap) :
    Computes method f.op cap := by
  have aligned := gate ok selected
  cases op : f.op <;> simp only [implements,op] at ok
  case lane =>
    obtain ⟨y,rfl,_⟩ := aligned _ _ op
    intro x
    simp [pickedByte ok.2.1 ok.2.2,resultWord]
  all_goals
    exact preserved ok (zeroWord (by simp [op,Shortcut.test]) selected)

structure Selected (f : Method find w p) (j : Job) (t : Faster) : Prop where
  picked : p.faster = some t
  shape : shortcutFits t f
  lane : LaneGate t.op j.cap
  call : Computes f t.op j.cap

include a in
theorem choose (static : eligible c.method) :
    p.path? w.vars s = some none ∨ ∃ f, p.path? w.vars s = some (some f) ∧ Selected c.method j f := by
  cases h : p.faster with
  | none => exact .inl (by simp [Plan.path?,h])
  | some fast =>
    simp only [eligible,h] at static
    have on := enabled_ a static.2.1
    by_cases used : fires fast j.cap
    · have ok := static.2.2.2.2
      exact .inr ⟨fast,by simp [Plan.path?,h,on,used],h,static,gate ok used,computes ok used⟩
    · exact .inl (by simp [Plan.path?,h,on,used])

end ViveProofs.Renderer.Views.Mapping
