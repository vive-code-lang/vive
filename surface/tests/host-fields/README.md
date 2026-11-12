# Checked one-hop host field projections

Selected follow-up to #74. Read [the candidate contract](CONTRACT.md) before
implementation. Explicit numeric conversion keeps raw host words out of inferred
Source domains; Bool fields retain exact Bool. Existing checked schema authority,
whole-root borrowing and native host ABI stay unchanged. Core callbacks remain
observable where the existing Host mapping allows effects; physical load counts
are a separate matter. Nested/owning/indexed/mutable projections remain excluded.

Literal candidate/Core/accessor controls and an original-object Rust observer
must be frozen before implementation. No new feature or performance result yet.
