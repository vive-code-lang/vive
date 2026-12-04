-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Tables
import ViveProofs.Effects.Environment.Providers
import ViveProofs.Effects.Authority

/-! The ordinary pipeline preserves the complete input signature
    at each name outside its emitted function table. The graph
    checker reports exactly its transitive spawn requirement. -/
namespace ViveProofs.Effects
open Vive.Surface

theorem Starts.external (start : Starts units imports catalog ext params env) (clear : Environment.External units n) :
    env.signatures[n]? = imports.signatures[n]? := by
  obtain ⟨_,next,_,load,provided,ready⟩ := start
  obtain ⟨_,rfl⟩ := Environment.imported ready
  change next.signatures[n]? = _
  rw [Environment.provider provided]
  exact Environment.external load clear

theorem Admits.external (ok : Admits units ext pub m) (apart : Absent m n) : Environment.External units n := by
  rintro ⟨p,u⟩ unit d mem f val mono eq
  let w : Elaboration.Work := ⟨p,d,f,u.statementHeads⟩
  have src : Generation.Authored units w := ⟨(p,u),unit,d,mem,f,val,by simp [mono],rfl⟩
  obtain ⟨row,seen,_,decl⟩ := ok.source.order.authored src
  exact apart row seen (by rw [decl]; exact eq)

theorem pipeline_external (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p)
    (apart : Absent p.checked n) : p.checked.types.signatures[n]? = imports.signatures[n]? := by
  obtain ⟨_,start,_,_,made,check_,_,view⟩ := pipeline_reads ok
  have before := ((admitted_bodies check_).trans view.bodies).symm.absent apart
  rw [←view.signatures,reported_external check_ before,incoming made before]
  exact start.external ((pipeline ok).external apart)

end ViveProofs.Effects
