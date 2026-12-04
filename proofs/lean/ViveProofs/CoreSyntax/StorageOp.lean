-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Arrays.Checked
import ViveProofs.CoreSyntax.StorageOp.Arrays.Lexical
import ViveProofs.CoreSyntax.StorageOp.Buffer.Checked
import ViveProofs.CoreSyntax.StorageOp.Bytes.Checked
import ViveProofs.CoreSyntax.StorageOp.Bytes.Lexical
import ViveProofs.CoreSyntax.StorageOp.Compact.Checked
import ViveProofs.CoreSyntax.StorageOp.Data.Checked
import ViveProofs.CoreSyntax.StorageOp.Data.Lexical
import ViveProofs.CoreSyntax.StorageOp.Fields
import ViveProofs.CoreSyntax.StorageOp.Floating.Checked
import ViveProofs.CoreSyntax.StorageOp.Integer.Checked
import ViveProofs.CoreSyntax.StorageOp.Key.Checked
import ViveProofs.CoreSyntax.StorageOp.Lane
import ViveProofs.CoreSyntax.StorageOp.Object.Bounds
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Checked
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Lexical
import ViveProofs.CoreSyntax.StorageOp.Sparse.Checked
import ViveProofs.CoreSyntax.StorageOp.WordOp.Inline

/-! Relational meanings of typed storage instructions and their
    connection to the linked grammar and production resolver. -/
