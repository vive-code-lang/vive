-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Linked.AppendReader
import Vive.Core.Reference.Library.Collection.Linked.SplitReader

/-! Transfers between two lists reserve space before moving any
    entry. The cost unit is the number of transferred items. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace LinkedTransfer
open Collection.Linked
def append := rule "Vive.Core.Reference.Library.Collection.Linked.Append.spec"
  "Two managed lists under one memory and policy"
  "Leaves the receiver holding its original sequence followed by the donor items, with the donor empty"
  "Refuses a failed reservation before moving items, retaining both input sequences"
  "Keeps both arena owners and their directory invariants. Moves the shorter sequence and charges only the larger allocation’s growth"
  "shorter list length" Append.spec Append.certify?
def cut := rule "Vive.Core.Reference.Library.Collection.Linked.Split.spec"
  "A managed list and a cut index"
  "Keeps the prefix and returns the suffix starting at the cut"
  "Refuses an invalid cut or denied allocation, retaining the original list and a vacant output"
  "Allocates for the shorter partition, moving it into a new arena. The original arena retains the longer partition"
  "shorter partition length" Split.spec Split.certify?
def registry : Registry
  | "list_split_off",[_] => some cut
  | "list_append",[_] => some append
  | _,_ => none
end LinkedTransfer
end Catalog

end ViveProofs.Libraries.Authored
