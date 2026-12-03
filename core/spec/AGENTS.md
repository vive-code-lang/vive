# Core specification context

This directory contains the Core language reference and its conformance fixtures. Read the [root contributor instructions](../../AGENTS.md), [documentation standard](../../docs/documentation.md) and [paired maintenance guide](../../docs/spec/README.md) before editing. Start with the same `VC-` rule in [Core](SPEC.md) and [Surface](../../surface/spec/SPEC.md).

- Check the parser, checker and public CLI for the profile you describe. Give the input, observable outcome and ownership state. Identify a candidate connector explicitly.
- Preserve stable anchors, including `VC-001` through `VC-020`. Keep System, typed storage, Rust-host and traversal profiles distinct. State the assumptions behind a theorem and the obligations of the native or host adapter.
- For editorial work, edit the authored Markdown and [regenerate both readers](../../docs/spec/README.md#normal-commands). Run edited examples through the commands readers use.
- For a contract change, update the [manifest](../../docs/spec/compatibility.json), both rules and their independent fixtures. Review the [source lock](../../docs/spec/README.md#source-review-and-revisions) deliberately. Record the compatibility impact and the exact cases exercised.
