-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Resolve
import ViveProofs.CoreSyntax.Physical.Assembly.Source
import ViveProofs.CoreSyntax.Physical.Assembly.Checked
import ViveProofs.CoreSyntax.Physical.Bindings.Linked
import ViveProofs.CoreSyntax.Physical.Nominal.Properties
import ViveProofs.CoreSyntax.Physical.Provider.Properties
import ViveProofs.CoreSyntax.Physical.Provider.Linked
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Published
import ViveProofs.CoreSyntax.Physical.Maps.Linked
import ViveProofs.CoreSyntax.Physical.Maps.Mapper

/-! The concrete syntax and admission of physical declarations. -/
