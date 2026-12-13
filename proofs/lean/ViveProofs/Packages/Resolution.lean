-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Specialization
import ViveProofs.Packages.Resolution.Priority

/-! Relate the worker named by a checked call or callback to the
    method selected from the original package contributions. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

/-- The linked symbol decodes to the instance the checked linker accepted
    for the original request, including its method bounds. -/
def Dispatch (methods : MethodTable) (linked : Checked) (named : Selection.Names)
    (request : ProcInstance) (symbol : String) : Prop :=
  ∃ impl, Resolves methods request impl ∧ linked.selectMethod request = .ok impl ∧
    Selection.instanceOf named symbol = some impl

/-- Two successful validations may allocate different symbol names. A
    coherent request resolves to the same typed worker in both graphs. -/
theorem Dispatch.same_instance (first : Dispatch methods linked named r symbol)
    (second : Dispatch other linked' named' r symbol')
    (same : ∀ row, (r.name, row) ∈ methods ↔ (r.name, row) ∈ other)
    (unique : Coherent methods r) :
    Selection.instanceOf named symbol = Selection.instanceOf named' symbol' := by
  obtain ⟨i, hi, _, h⟩ := first
  obtain ⟨j, hj, _, h'⟩ := second
  rw [h, h', unique i j hi ((resolves_congr same).mpr hj)]

theorem call (cert : Selection.Validation src linked graph named root)
    (o : Selection.Original cert.context i raw a)
    (site : Alignment.Site cert.meaning graph cert.forward.names a b pc j)
    (hit : raw.code[pc]? = some (.step (.call n ts args ws) y z)) :
    let request := ProcInstance.ofCall n ts (raw.decl.params.zip i.types)
    ∃ symbol l r projected, Dispatch src.bindings linked named request symbol ∧
      symbol ∈ cert.forward.names ∧ Selection.specializedWindows src raw.decl (raw.decl.params.zip i.types) args ws = some projected ∧
      b.code[Alignment.head b j]? = some (.step (.call symbol [] args projected) l r) := by
  obtain ⟨impl, symbol, l, r, projected, chosen, checked, instance_, inside, windows, code, _⟩ := cert.call o site hit
  exact ⟨symbol, l, r, projected, ⟨impl, choose_sound chosen, checked, instance_⟩, inside, windows, code⟩

theorem callback (cert : Selection.Validation src linked graph named root)
    (o : Selection.Original cert.context i raw a)
    (body : Alignment.Body cert.meaning graph cert.forward.names a b)
    (hit : raw.decl.callback = some (n, ts)) :
    let request := ProcInstance.ofCall n ts (raw.decl.params.zip i.types)
    ∃ symbol, Dispatch src.bindings linked named request symbol ∧
      symbol ∈ cert.forward.names ∧ b.decl.callback = some (symbol, []) := by
  obtain ⟨impl, symbol, chosen, checked, instance_, rest⟩ := cert.callback o body hit
  exact ⟨symbol,⟨impl, choose_sound chosen, checked, instance_⟩, rest⟩

end ViveProofs.Packages.Resolution
