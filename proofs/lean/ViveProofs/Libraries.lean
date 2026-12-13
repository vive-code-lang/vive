-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored
import ViveProofs.Libraries.IndexedSort
import ViveProofs.Libraries.StructuralKeys
import ViveProofs.Libraries.Resident
import ViveProofs.Libraries.BTree
import ViveProofs.Libraries.Slices

/-! # Functional specifications of authored libraries

The inventory in `Libraries/Authored.lean` records each public signature
and its checked instances, including the exact exit frames and any
registered functional rule. Use `librarySemantics` for the rule and
Reference instruction bound of an individual procedure. -/
