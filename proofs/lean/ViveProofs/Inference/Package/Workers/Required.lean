-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Names
import ViveProofs.Inference.Templates.Pipeline

/-! The physical names assigned to two generated positions within
    one consumer coincide exactly when the positions are identical.
    A public scheme's physical name includes the consumer identity
    even when its type argument belongs to a private domain. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (RequiredUnits)
open Vive.Surface.Package.RequiredUnits (instanceSymbol)
open Templates (Worker Report Key suffix key)

theorem naming (req : RequiredUnits) (consumer targets)
    (made : Worker env (Templates.schemes env units) log k n f) :
    req.symbol consumer targets f = instanceSymbol (owner req consumer k.1) n := by
  rw [worker _ _ _ made.origin,made.owner,made.name]

theorem index_iff (req : RequiredUnits) (consumer targets)
    (h : Report units ws (Templates.schemes first.env units) pub first s q log fs)
    (left : ws.size ≤ i) (right : ws.size ≤ j) (row : fs[i]? = some f) (col : fs[j]? = some g) :
    req.symbol consumer targets f = req.symbol consumer targets g ↔ i = j := by
  constructor
  · intro same
    obtain ⟨_,_,_,_,l⟩ := h.published.position left row
    obtain ⟨_,_,_,_,r⟩ := h.published.position right col
    exact h.published.unique left right row col ((physical_iff _ _ _ _ _ _ l.origin r.origin).mp same).2
  · rintro rfl
    rw [Option.some.inj (row.symm.trans col)]

theorem arguments_iff (req : RequiredUnits) (consumer targets)
    (h : Report units ws (Templates.schemes first.env units) pub first s q log fs)
    (a : Templates.Key) (b : Templates.Key) (first_ : s.names[a]? = some n) (second : s.names[b]? = some m)
    (row : fs[ws.size + suffix n]? = some f) (col : fs[ws.size + suffix m]? = some g) :
    req.symbol consumer targets f = req.symbol consumer targets g ↔ a = b := by
  rw [index_iff _ _ _ h (by omega) (by omega) row col]
  constructor
  · intro same
    obtain ⟨f',at_,l⟩ := h.published.worker _ _ first_
    obtain ⟨g',where_,r⟩ := h.published.worker _ _ second
    rw [same,where_] at at_
    cases Option.some.inj at_
    rw [←l.name,r.name] at first_
    exact h.published.numbered.unique _ _ _ first_ second
  · rintro rfl
    rw [Option.some.inj (first_.symm.trans second)]

theorem request {req : RequiredUnits} {out : CheckedModule}
    (h : Report units ws (Templates.schemes first.env units) req.names first s q log out.functions)
    (consumer targets) (mem : call ∈ q.templateCalls) (selected : req.names.contains call.template.text) :
    ∃ arg n f, Templates.Argument q call arg ∧ out.functions[ws.size + suffix n]? = some f ∧
      Worker first.env (Templates.schemes first.env units) log (key call arg) n f ∧
      req.symbol consumer targets f = instanceSymbol (some consumer) n := by
  obtain ⟨arg,n,f,_,ty,at_,made,_⟩ := h.request mem
  refine ⟨arg,n,f,ty,at_,made,?_⟩
  rw [naming req consumer targets made]
  simp [owner,key,selected]

end ViveProofs.Inference.Package.Workers
