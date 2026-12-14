-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorInto.Methods

namespace ViveProofs.Libraries.Authored.Catalog.VectorInto
open Vive.Core.Reference.Library

def start := Rule.ofCounted VectorInto.Methods.start
def endpoint (back : Bool) := Rule.ofCounted (VectorInto.Methods.endpoint back)
def length := Rule.ofCounted VectorInto.Methods.length
def borrowed := Rule.ofCounted VectorInto.Methods.borrowed
def recover := Rule.ofCounted VectorInto.Methods.recover
def finalize := Rule.ofCounted VectorInto.Methods.finalize

def registry : Registry := Rule.countedRegistry VectorInto.Methods.registry

end ViveProofs.Libraries.Authored.Catalog.VectorInto
