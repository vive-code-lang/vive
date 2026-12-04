-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Copy

/-! Additional guarantees for groups that use the runtime copy helper. -/
namespace Vive.Compiler.Coverage.ViewCopies

def used (workers : List (Core.Native.ViewC.Group.Member p texts)) := !(Core.Native.ViewC.Group.copyPairs workers).isEmpty

def names (selected : Bool) := if !selected then [] else [
  "ViveProofs.Renderer.Views.ABI.Operands.separation","ViveProofs.Renderer.Views.Group.pairAt",
  "ViveProofs.Renderer.Views.ByteCopy.replay","ViveProofs.Renderer.Views.ByteCopy.native",
  "ViveProofs.Renderer.Views.Mapping.replay","ViveProofs.Renderer.Views.Mapping.native"]

def guarantees (selected : Bool) := if !selected then [] else [
  "Public preflight and the intervening calls establish disjoint ranges for each fused byte copy. The parsed copy and its publication produce the same parameter values and bytes as the scalar traversal"]

def requires (selected : Bool) := if !selected then [] else [
  "Linking vv_copy_disjoint to its memcpy segments uses a header accepted by Vive.C.Copying.read and distinct representable, nonnull addresses for every live byte"]

end Vive.Compiler.Coverage.ViewCopies
