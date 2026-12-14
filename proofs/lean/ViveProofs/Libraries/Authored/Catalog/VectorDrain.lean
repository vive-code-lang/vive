-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.Authored.Catalog.VectorSplice
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorDrain.Methods

namespace ViveProofs.Libraries.Authored.Catalog.VectorDrain
open Vive.Core.Reference.Library

def reverse := Rule.ofCounted VectorDrain.Methods.reverse
def rotate := Rule.ofCounted VectorDrain.Methods.rotate
def start := Rule.ofCounted VectorDrain.Methods.start
def endpoint (back : Bool) := Rule.ofCounted (VectorDrain.Methods.endpoint back)
def count := Rule.ofCounted VectorDrain.Methods.count
def view := Rule.ofCounted VectorDrain.Methods.view
def recover := Rule.ofCounted VectorDrain.Methods.recover
def dispose := Rule.ofCounted VectorDrain.Methods.dispose
def discard := Rule.ofCounted VectorDrain.Methods.discard

def registry : Registry := Rule.countedRegistry VectorDrain.Methods.registry

end ViveProofs.Libraries.Authored.Catalog.VectorDrain
