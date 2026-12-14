-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Windows

namespace ViveProofs.Libraries.Authored.Catalog.Windows
open Vive.Core.Reference.Library

open Vive.Core Reference.Library.Collection
def make (c : Contract) (name input result failure frame : String) :=
  Rule.ofCounted (Methods.Windows.make c name input result failure frame)
def mathematical (c : Contract) (name input result failure frame : String)
    (encode : I → Input) (spec : I → Adapter.Call) (agrees : ∀ x, c.spec (encode x) = spec x) :=
  Rule.ofCounted (Methods.Windows.mathematical c name input result failure frame encode spec agrees)

def registry : Registry := Rule.countedRegistry Collection.Methods.Windows.registry

end ViveProofs.Libraries.Authored.Catalog.Windows
