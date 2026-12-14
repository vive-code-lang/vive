-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Capacity

namespace ViveProofs.Libraries.Authored.Catalog.Capacity
open Vive.Core.Reference.Library

def reserve (s : Collection.Capacity.Style) (exact_ : Bool) :=
  Rule.ofCounted (Collection.Methods.Capacity.reserve s exact_)
def shrink (s : Collection.Capacity.Style) (fit : Bool) :=
  Rule.ofCounted (Collection.Methods.Capacity.shrink s fit)
def box := Rule.ofCounted Collection.Methods.Capacity.box
def recover := Rule.ofCounted Collection.Methods.Capacity.recover
def borrowed := Rule.ofCounted Collection.Methods.Capacity.borrowed

def registry : Registry := Rule.countedRegistry Collection.Methods.Capacity.registry

end ViveProofs.Libraries.Authored.Catalog.Capacity
