-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Flow
import ViveProofs.Renderer.Floating.Flow.Execution
import ViveProofs.Renderer.Floating.Header

/-! Check a mixed worker emitted for the root selected from captured
    source files. The image exposes the execution proof at every fuel. -/

namespace ViveProofs.Renderer.Floating.Flow
open Vive.Core Native
open FloatingC.Flow (Issued)

abbrev FileCertificate (files : Vive.Source.Files) (name : String) := Floating.FileCertificate files name Issued

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) :=
  certifyFileWith FloatingC.Flow.inspect files name

end ViveProofs.Renderer.Floating.Flow
