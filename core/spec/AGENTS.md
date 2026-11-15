# Core specification context

Read the root `AGENTS.md`, the paired `surface/spec/SPEC.md` and `docs/spec/README.md` before changing this reference. This directory owns specification documentation and conformance fixtures, not Core implementation files.

Preserve the VC-001 through VC-020 contract set and the shared compatibility manifest. Update both specs for a cross-layer change, keep generated HTML current and review the source lock deliberately. Never label a pending Surface connector as implemented merely because documents match.

Check the current parser, checker and CLI behavior. Keep System, typed storage, Rust-host and traversal profiles distinct. Preserve exact theorem assumptions and native/host trust boundaries. Run the affected public conformance cases; keep candidate Surface grammar and historical controls out of Core executable claims.
