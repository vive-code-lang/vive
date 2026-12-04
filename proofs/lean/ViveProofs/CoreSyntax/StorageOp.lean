-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Worker
import ViveProofs.CoreSyntax.StorageOp.Bound.Reader
import ViveProofs.CoreSyntax.StorageOp.Early.Checked
import ViveProofs.CoreSyntax.StorageOp.Inclusion.Line
import ViveProofs.CoreSyntax.StorageOp.Original.Reader
import ViveProofs.CoreSyntax.StorageOp.Original.Worker
import ViveProofs.CoreSyntax.StorageOp.Prepared.Stages
import ViveProofs.CoreSyntax.StorageOp.Resolver.Code
import ViveProofs.CoreSyntax.StorageOp.Resolver.Complete

/-! Relational meanings of typed storage instructions and their
    connection to the linked grammar and production resolver. -/
