-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorSplice.Methods

namespace ViveProofs.Libraries.Authored.Catalog.VectorSplice
open Vive.Core.Reference.Library

def start := Rule.ofCounted VectorSplice.Methods.start
def endpoint (back : Bool) := Rule.ofCounted (VectorSplice.Methods.endpoint back)
def count := Rule.ofCounted VectorSplice.Methods.count
def recover := Rule.ofCounted VectorSplice.Methods.recover
def settle := Rule.ofCounted VectorSplice.Methods.settle

def registry : Registry := Rule.countedRegistry VectorSplice.Methods.registry

end ViveProofs.Libraries.Authored.Catalog.VectorSplice
