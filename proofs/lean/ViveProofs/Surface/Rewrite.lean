-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Total
import ViveProofs.Surface.Rewrite.Scopes

/-! A shared syntax relation for name resolution and numeric instance
    substitution. `Rewrite.block_iff` characterizes the production
    rewrite for every statement and expression form from the supplied
    token and field policies. `Total.block` covers total substitutions.
    `block_scope` preserves lexical task scopes under any name policy. -/
