-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Linked.ExtractRun
import Vive.Core.Reference.Library.Collection.Linked.ExtractProof

/-! A lazy list filter preserves the order of the survivors, with
    one item transferred to the caller for each removal. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace LinkedExtract
open Collection.Linked
private def domain := "A represented list with a processed prefix and an unvisited suffix"
private def ok := "Always succeeds on the given input"
private def frame := "Preserves the sequence, its arrays and memory"
def make := Windows.mathematical Extract.build "Linked.Extract.make" domain
  "Begins a lazy extraction at the front" ok frame Full.input Extract.make Extract.make_eq
def close := Windows.mathematical Extract.recover "Linked.Extract.close" domain
  "Recovers the list with its processed prefix and untouched suffix" ok frame Extract.Scan.input Extract.close Extract.close_eq
def take := rule "Vive.Core.Reference.Library.Collection.Linked.Extract.remove"
  "A suspended visitor holding the vacant slot of the selected node between two represented segments"
  "Unlinks the vacancy, returning the scan at its successor. The caller retains the item" ok
  "Preserves the two arrays and memory, adding the vacant handle to the free chain"
  "constant" Extract.remove Extract.certify?
def registry : Registry
  | "list_extract_if",[_] => some make
  | "list_extract_close",[_] => some close
  | "list_extract_take",[_] => some take
  | _,_ => none
end LinkedExtract
end Catalog

end ViveProofs.Libraries.Authored
