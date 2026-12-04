-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Sync.Pthreads
import Vive.C.Sync.Joined.Public

/-! The joined cancellation proof for an installed source client.
    Its constants are inferred from the source, including the
    cleanup increment in the worker’s failure path. -/
namespace ViveProofs.Protocols.Sync.Joined

open Vive.C.Sync.Joined (Certificate Exact certify?)
open Vive.C.Sync.Runtime (Returned)
abbrev Selected (text : String) (files : Vive.Source.Files) (name : String) :=
  Pthreads.Installation text files name name Certificate

def select (text : String) (files : Vive.Source.Files) (name : String) : Vive.Core.Result (Selected text files name) :=
  Pthreads.install text (Library.capture (kind := Certificate) (fun p q => (certify? p q).map .ok) files name name)

theorem Selected.result (s : Selected text files name)
    (ret : Returned s.provider e s.body.program options s.body.proc policy #[none] m h ticks admit ok slots mem k) :
    Exact s.body.protocol.config s.body.protocol.seed text h k ok slots :=
  s.body.protocol.exact_ ret

end ViveProofs.Protocols.Sync.Joined
