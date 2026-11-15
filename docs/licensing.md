# License and third-party notices

Original Vive work is licensed under **Apache License 2.0 with the LLVM exception**. The SPDX identifier is `Apache-2.0 WITH LLVM-exception`.

The authoritative texts are the complete [license](../LICENSE) and [attribution notice](../NOTICE). This is the default for original Vive compiler, Core, Surface, runtime, standard-library, example, proof, documentation and artwork contributions, except where separate notices apply. Contributors retain copyright in their respective contributions.

## Programs built with Vive

Using Vive does not by itself choose a license for your own source code. Separately incorporated libraries and other third-party materials retain their applicable terms.

The LLVM exception allows certain Vive portions embedded into object code as a result of compilation to be redistributed without the conditions of Apache sections 4(a), 4(b) and 4(d). It also contains a conditional GPLv2 compatibility provision. It does not waive every condition or relicense copied source files. The complete exception in [LICENSE](../LICENSE) governs.

## Bundled fonts

These fonts remain under **SIL Open Font License 1.1**, with their original notices intact:

| Font | License and copyright notice |
| --- | --- |
| Bricolage Grotesque | [bricolage-OFL.txt](../assets/fonts/bricolage-OFL.txt) |
| Source Sans 3 | [source-sans-OFL.txt](../assets/fonts/source-sans-OFL.txt) |
| Source Code Pro | [source-code-OFL.txt](../assets/fonts/source-code-OFL.txt) |

The [font manifest](../assets/fonts/manifest.json) records source URLs and hashes. Copies of the font notices are also included under `assets/brand/licenses/` for the brand pack.

## Retained upstream research material

Source excerpts, quoted material and upstream context in research patches retain their original copyrights and applicable terms. The project license applies to original Vive contributions; it does not grant new rights over third-party material.

The Rust query substitution patch includes context from `sourcenetwork/defradb.rs` at `76e33a06a85d4e5108a59f2aac92070df70e51de`. That revision's workspace manifest and README declare `Apache-2.0 OR MIT`, and the query crate inherits the workspace license. Its `licenses/` directory also contains the following documents, retained here verbatim:

| Upstream document | Retained copy |
| --- | --- |
| Apache License 2.0, with D2 Foundation attribution | [APL.txt](third-party/defradb-rust-76e33a06/APL.txt) |
| Business Source License 1.1, with its original parameters | [BSL.txt](third-party/defradb-rust-76e33a06/BSL.txt) |
| DefraDB Community License Agreement | [DCL.txt](third-party/defradb-rust-76e33a06/DCL.txt) |

The [provenance record](third-party/defradb-rust-76e33a06/provenance.json) records the exact revision, Git blobs and SHA-256 hashes. Retaining these records does not resolve the scope of the differing upstream declarations or extend the LLVM exception to upstream code. Confirm the applicable upstream terms before reusing that material in a product. Independently fetched Go/Rust checkouts, external tools and dependencies remain governed by their own terms.

## Contributions and redistribution

Submit original contributions under the project license unless a different arrangement is explicitly agreed. Preserve existing notices when importing or adapting third-party material, record its source and revision, and retain the applicable license text. A new SPDX header must not replace an upstream license declaration.

When redistributing Vive source or asset bundles, include the project license, applicable attribution notices and the licenses of bundled third-party material. Follow the complete license terms for each distribution. The project license grants no general permission to use Vive trade names, trademarks or branding beyond Apache section 6.

## Generated libraries and binary packages

Surface’s `build-lib` ships the project license and notice as `VIVE-LICENSE.txt` and `VIVE-NOTICE.txt`. Its manifest lists the files included in that SDK. The [AV1 library](../benchmarks/results/2026-11-15-surface-native-groups-lto/README.md) was built from [Source marked LGPL-2.1-or-later](../surface/tests/algorithms/av1-sized-header/source.vive). The application supplied the [FFmpeg license text](../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1) alongside the generated SDK.

When assembling a distribution, collect applicable notices for the Source modules, Core providers, libraries and assets you ship. Include imported modules when a wrapper is the public entry point. Core’s `vive package pack` distributes interfaces, optional checked bodies and native objects in a `.vpkg`. A downstream consumer can use those binaries without access to the source comments. Carry the source package’s applicable license and attribution materials with the binary package when handing it to another team.

## Authoritative texts

- [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0)
- [LLVM exception](https://spdx.org/licenses/LLVM-exception.html)
