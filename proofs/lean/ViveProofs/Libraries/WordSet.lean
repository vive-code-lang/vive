-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Module
import ViveProofs.Libraries.WordSet.Read
import ViveProofs.Libraries.WordSet.Write
import ViveProofs.Libraries.WordSet.Clear
import ViveProofs.Libraries.WordSet.Init

/-! Functional contracts for the declared word-set interface. -/
namespace ViveProofs.Libraries.WordSet
open Vive.Core.Reference.Library.WordSet

inductive Member where
  | init | read (q : Read.Query) | clear | write (insert : Bool)
  deriving DecidableEq
def Member.name : Member → String
  | .init => "init" | .read q => q.name | .clear => "clear" | .write b => writeName b
def Member.all := [Member.init,.clear,.write true,.write false] ++ Read.Query.all.map Member.read
theorem Member.covers (q : Member) : q∈all := by
  cases q with
  | read r => cases r <;> decide
  | write b => cases b <;> decide
  | _ => decide

def Claim (s : Supplied.Snapshot) : Member → Type
  | .init => InitCertificate s "init"
  | .read q => ReadCertificate s q.name q
  | .clear => ClearCertificate s "clear"
  | .write b => WriteCertificate s (writeName b) b
def spec : Interface Member where
  name := "std.hashset"
  forwarding := true
  operations := Member.all
  covers := Member.covers
  root := Member.name
  Claim := Claim
  select
    | .init,t => inspectInit t
    | .read q,t => inspectRead t q
    | .clear,t => inspectClear t
    | .write b,t => inspectWrite t b

def certifyModule (s : Supplied.Snapshot) := spec.certify s
end ViveProofs.Libraries.WordSet
