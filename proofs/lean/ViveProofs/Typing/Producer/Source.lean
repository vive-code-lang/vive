-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import ViveProofs.Typing.Producer.Local

/-! Source entry points consume exactly the graph supplied by ordinary
    admission. Each locally checked body has the same principal-mask
    guarantee, including bodies linked from another module. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem modules_emitted (hit : Vive.Compiler.check modules configure = .ok p) : Emitted p := by
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  exact check_emitted hit

theorem files_emitted (hit : Vive.Compiler.fromFiles files configure = .ok p) : Emitted p := by
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  exact modules_emitted hit

theorem source_emitted (hit : Vive.Compiler.fromSource text = .ok p) : Emitted p := by
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  exact modules_emitted hit

theorem files_local (hit : Vive.Compiler.fromFiles files configure = .ok p) (local_ : LocalProgram p) :
    (certify p root).isOk ↔ Resolved p root (CallFrame.infer p) := (files_emitted hit).certifies local_

theorem source_local (hit : Vive.Compiler.fromSource text = .ok p) (local_ : LocalProgram p) :
    (certify p root).isOk ↔ Resolved p root (CallFrame.infer p) := (source_emitted hit).certifies local_

end ViveProofs.Typing.Producer
