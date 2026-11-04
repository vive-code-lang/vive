# Provenance and limits

Independent experiments and source review were recorded on 2026-11-04 UTC. The original per-command JSON records did not all carry timestamps; none are invented here. This candidate was curated afterward. It contains authored controls and generated receipts, not private collaboration history, credentials, third-party documentation dumps or peer experiments.

| Item | Exact recorded pin / limit |
|---|---|
| Rust compiler | `rustc 1.87.0`, commit `17067e9ac6d7ecb70e50f92c1944e545188d2359`, commit date 2025-05-09, LLVM 20.1.1; target `x86_64-unknown-linux-gnu` |
| C/C++ compiler | Clang 18.1.8, target `x86_64-pc-linux-gnu`; the version receipt records no underlying source commit, so none is claimed |
| Disassembly/symbol tools | Historical `objdump -drwC` and `nm -S --size-sort`; their versions were not recorded. The replay proposal records them for future runs |
| Initial Vive context | `82a4227dbeec994115dcca1e4a918fd4a9c12cd4`, captured by the historical Git receipt; these experiments compile their own source, not the Vive compiler |
| Later Core source audit | `e8e686e10281bc1e1afd73dd0c33d32d15003f5c`, read through published Git blobs only; independent note included |
| Experiment source revision | Uncommitted authored sources, not represented as code contained in the Vive base revision. Exact SHA-256 hashes and unchanged source correspondence are in `CURATION.json` |
| Package/build tools | No Cargo, external packages or installed toolchain changes used by these controls |

Original command/result receipts retain exact flags, status and outputs, apart from the declared experiment-path replacement. Corrected C++ commands originally ran from the repository root with relative paths; initial Rust/C commands used absolute experiment paths. The placeholder consistently identifies the same experiment root. Paths inside Rust's public `/rustc/<commit>/...` diagnostic references are not private filesystem locations and remain unchanged.

Interpretation sources from the independent research are pinned below. They are links, not vendored files. A newer source-document pin is not the compiler version executed by the controls.

- [Rust Reference](https://github.com/rust-lang/reference/tree/3989fe91f1a601b51684a582ad17b2503f221787), revision `3989fe91f1a601b51684a582ad17b2503f221787`: Copy, moves, destruction and expressions.
- [rustc development guide](https://github.com/rust-lang/rustc-dev-guide/tree/a29f8285990b8254783202aa0d86322eb21edf61), revision `a29f8285990b8254783202aa0d86322eb21edf61`: monomorphization and cross-crate implementation context.
- [LLVM language reference](https://github.com/llvm/llvm-project/blob/fb288ec4774f8664b165f6e302db5be8b30a41da/llvm/docs/LangRef.md), revision `fb288ec4774f8664b165f6e302db5be8b30a41da`: access/capture vocabulary. Observable address information can be capture even without retaining dereferenceable provenance; do not label the identity counterexample `captures(none)`.
- [Swift SIL types](https://github.com/swiftlang/swift/blob/6ebd99153d0a9e23fee341885944b4f7297572c4/docs/SIL/Types.md), revision `6ebd99153d0a9e23fee341885944b4f7297572c4`: ownership and direct/indirect convention precedent; no Swift execution in this packet.
- [Modular lifecycle source](https://github.com/modular/modular/blob/3efec3b45333a7e1ab395b6227c4a159db708ca5/Mojo/docs/site/manual/lifecycle/trivial.mdx), revision `3efec3b45333a7e1ab395b6227c4a159db708ca5`: distinguishes register passability from copyability and trivial destruction. Its author verification annotation names Mojo `1.2.0.dev2026101520 (d2872eb2)`, not a compiler executed here. Rendered docs labeled 1.2.0 and the nightly lifecycle page must not be combined into a locally verified release claim.

These observations are finite controls, not proofs of all valid Rust/C/C++ programs or any new Vive language design. In particular, noescape is not sufficient for snapshot equivalence; target ABI, identity, alias mutation, callbacks, validity, publication and ownership remain separate obligations. No timing was measured. No complete deployment, native proof, generic-sharing optimum or whole-agent token-cost claim follows.
