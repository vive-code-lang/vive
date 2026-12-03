-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Model

/-! The ABI permits eight widths. Within each width, the byte
    loop has a known trip count and only two preflight decisions
    depend on the descriptor and candidate word. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
abbrev Width := Fin 8
def size (w : Width) := w.val+1
theorem size_pos (w : Width) : 0<size w := by unfold size; omega
theorem size_fit (w : Width) : size w ≤ 8 := w.isLt
inductive Route where | zero | large | short (w : Width) | run (w : Width) (fits : Bool)
  deriving DecidableEq
def Route.all : List Route := [.zero,.large] ++ (List.finRange 8).flatMap fun w => [.short w,.run w false,.run w true]
theorem Route.covers (t : Route) : t ∈ all := by
  cases t with
  | zero | large => decide
  | short w => simp [all]; exact (show ∀ i : Width, i ∈ List.finRange 8 by decide) w
  | run w b => cases b <;> simp [all] <;> exact (show ∀ i : Width, i ∈ List.finRange 8 by decide) w

def classify (r : Request) :=
  if h : r.good then
    let k : Width := ⟨r.n-1,by have := h.2; omega⟩
    if r.room then Route.run k (decide r.fits) else .short k
  else if r.n = 0 then .zero else .large
def Holds (r : Request) : Route → Prop
  | .zero => r.n=0
  | .large => 8<r.n
  | .short w => size w = r.n ∧ ¬r.room
  | .run w b => size w = r.n ∧ r.room ∧ decide r.fits = b
theorem holds (r : Request) : Holds r (classify r) := by
  unfold classify
  split
  · rename_i h
    have nz := h.1
    have eq : r.n-1+1=r.n := by omega
    dsimp only; split
    · exact ⟨eq,by assumption,rfl⟩
    · exact ⟨eq,by assumption⟩
  · rename_i bad; split
    · assumption
    · change 8<r.n; unfold Request.good at bad; omega

abbrev Input := Sample classify
theorem path (x : Input t) : Holds x.val t := by have h := holds x.val; rw [x.property] at h; exact h
def width : Route → Nat | .short w | .run w _ => size w | _ => 0
def works (w : Width) (b : Bool) := b || size w == 8
def status (q : Operation) : Route → Mode
  | .zero | .large => .invalid
  | .short _ => .short
  | .run w b => if q = .write ∧ !(works w b) then .wide else .ready

theorem good {r : Request} (h : size w = r.n) : r.good := by unfold Request.good; rw [←h]; exact ⟨size_pos w,size_fit w⟩
theorem fits8 (r : Request) (h : r.n = 8) : r.fits := by unfold Request.fits; rw [h]; exact r.value.toNat_lt
theorem works_ (x : Input (.run w b)) : x.val.fits ↔ works w b := by
  obtain ⟨eq,_,e⟩ := path x
  have fit := fits8 x.val
  have t : x.val.fits ↔ b = true := by simp only [←e,decide_eq_true_eq]
  simp [works,eq,←t]
  exact fit

theorem selected (x : Input t) (q : Operation) : mode q x.val = status q t := by
  have h := path x
  cases t
  · have no : ¬x.val.good := by change x.val.n=0 at h; unfold Request.good; omega
    simp [mode,no,status]
  · have no : ¬x.val.good := by change 8<x.val.n at h; unfold Request.good; omega
    simp [mode,no,status]
  · simp [mode,good h.1,h.2,status]
  · simp [mode,good h.1,h.2.1,status,works_ x]

theorem run_width (x : Input (.run w b)) : x.val.n = size w := (path x).1.symm
theorem room (x : Input (.run w b)) : size w ≤ x.val.view.length := by rw [(path x).1]; exact (path x).2.1
theorem complete (x : Input t) (h : status q t = .ready) : width t = x.val.n := by
  cases t <;> first | contradiction | exact (path x).1

end Vive.Core.Reference.Library.Endian
