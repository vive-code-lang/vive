-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Deadline
import ViveProofs.Scheduling.Admission.Dynamic.External.ForecastFinite
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Words
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Measurement
import ViveProofs.Scheduling.Admission.Dynamic.Playback
import ViveProofs.Scheduling.Admission.Dynamic.External.Keyed
import ViveProofs.Scheduling.Admission.Dynamic.External.Repair
import ViveProofs.Scheduling.Admission.Dynamic.External.Unique
import ViveProofs.Scheduling.Admission.Dynamic.External.Recorded
import ViveProofs.Scheduling.Admission.Dynamic.External.Queries
import ViveProofs.Scheduling.Admission.Dynamic.External.Parked
import ViveProofs.Expressions.Clients

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open ViveProofs.Expressions

abbrev Client (input : ViveProofs.Supplied.Snapshot) (name target : String) (nominal := false) :=
  Translation Clients.Sources.meaning (Clients.sources input) (Clients.compiled input) name target nominal

private def reader (src : Clients.Sources) (names : Selection.Names) :
    Result (Lexical.Verifier src.meaning × (String → String)) := do
  let (v,bind_) ← Lexical.Borrowed.frontendVerifier src.client names
  return (Lexical.Borrowed.Verifier.supply _ v (Lexical.Services.supplied src.client src.library),bind_)

def client (input : ViveProofs.Supplied.Snapshot) (name : String) (target := name) (nominal := false) :
    Result (Client input name target nominal) :=
  Translation.read (meaning := Clients.Sources.meaning) reader (Clients.sources input) (Clients.compiled input) name target nominal

end ViveProofs.Scheduling.Admission.Dynamic.External
