-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Collection.Ring.Methods

namespace ViveProofs.Libraries.Authored.Catalog.MutableRing
open Vive.Core.Reference.Library.Collection.Ring

def start (range_ : Bool) := Rule.ofCounted (Methods.start range_)
def both := Rule.ofCounted Methods.both
def measure (pair : Bool) := Rule.ofCounted (Methods.measure pair)
def pick (q : Query) := Rule.ofCounted (Methods.pick q)
def put (k : Kind) := Rule.ofCounted (Methods.put k)
def close := Rule.ofCounted Methods.close
def registry : Registry := fun name types => (Methods.registry name types).map Rule.ofCounted

end ViveProofs.Libraries.Authored.Catalog.MutableRing
