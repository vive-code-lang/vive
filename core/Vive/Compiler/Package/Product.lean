-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Core.Check.Admission

/-! Checked package results and the inputs retained for the next edit. -/
namespace Vive.Compiler.Package
open Core

/-- A fresh snapshot can be reused directly in memory or streamed to disk.
    Disk readers compare the same normalized data without decoding old trees. -/
inductive InputKey where
  | fresh (inputs : Admission.Inputs)
  | stored (bytes : String)
  deriving Inhabited

structure Previous extends SavedFrame where
  key : InputKey
  deriving Inhabited

structure MemberReads where
  calls : List String
  records : List String

structure AdmissionReport where
  image : Unit
  dependencies : List (String × MemberReads)
  checked : List String
  reused : List String
  reads : List String
  applications : List (String × List Ty)
  overrides : List (String × Option Ty)

structure Product extends AdmissionReport where
  cache : List (String × Previous)
  recordTerms : RecordTerms
  /-- Kept in memory for a source contract, outside the published image and edit cache. -/
  reviewWorkers : List CheckedProc := []

end Vive.Compiler.Package
