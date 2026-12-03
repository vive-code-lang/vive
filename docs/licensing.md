# License and third-party notices

Original Vive code, proofs, documentation and artwork use **Apache License 2.0 with the LLVM exception** (`Apache-2.0 WITH LLVM-exception`). Contributors retain copyright in their work. Files adapted from other projects and bundled fonts carry their own terms. The root files provide Vive’s complete terms and attribution. [LICENSE](../LICENSE) · [NOTICE](../NOTICE)

## Contributions and redistribution

- **Writing original material.** Submit it under the project license unless you explicitly agree on a different arrangement.
- **Importing or adapting material.** Record the upstream repository, revision and path. Preserve its copyright, SPDX declaration and license text with the import, including source excerpts and patch context. Check the notices for the specific files you use.
- **Preparing a release.** Include Vive’s license and applicable attribution with source or asset bundles. Trace each distributed component through its imports, native providers, linked libraries and assets. Collect the applicable third-party texts and check the final archive. Apache section 6 limits use of Vive’s names and trademarks to the purposes stated there.

## Programs built with Vive

You choose the license for your own program. If compilation embeds portions of Vive in your object code, the LLVM exception lets you redistribute those embedded portions in object form without meeting Apache sections 4(a), 4(b) and 4(d). The exception also has a conditional provision for combinations with GPLv2 software. Copied source and separately incorporated libraries retain their applicable terms. [Complete exception](../LICENSE)

## Generated libraries and binary packages

| What you ship | Where to find the notices |
| --- | --- |
| Surface library from `./surface/vive build-lib` | The SDK contains `VIVE-LICENSE.txt` and `VIVE-NOTICE.txt`, listed in `manifest.json`. Add the notices for your source modules and providers to the enclosing distribution. [Library guide](../surface/BUILDING.md) |
| Core package from `./vive package pack` | The `.vpkg` carries interfaces, checked bodies and native objects. Deliver the applicable license and attribution files alongside it, including those from dependencies whose code it contains. [Package guide](../core/design/packages.md) |
| `vive-compiler` Python wheel | The wheel’s `.dist-info/licenses/` directory contains Vive’s `LICENSE` and `NOTICE` and Lean’s `lean/LICENSE` and `lean/LICENSES`. [Wheel builder](../python/backend.py) |
| C sources from `python -m vive.stage` | The output directory contains Vive’s `LICENSE` and `NOTICE` beside `sources.cmake`. Carry them with the staged runtime and add the terms for the modules you export. [Python integration](../python/README.md) |

For example, the AV1 header reader declares `LGPL-2.1-or-later`. Its benchmark copied the FFmpeg license alongside the SDK and counted both sets of notices in the installed size. [Source](../surface/tests/algorithms/av1-sized-header/source.vive) · [FFmpeg license](https://github.com/vive-code-lang/ffmpeg/blob/main/ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1) · [Installation record](../benchmarks/results/2026-11-15-surface-native-groups-lto/README.md)

## Bundled fonts

Keep each font’s copyright notice and **SIL Open Font License 1.1** with the font. The brand kit includes copies in `licenses/` alongside the project’s root notices. [Font manifest](../assets/fonts/manifest.json) · [Bricolage Grotesque](../assets/fonts/bricolage-OFL.txt) · [Source Sans 3](../assets/fonts/source-sans-OFL.txt) · [Source Code Pro](../assets/fonts/source-code-OFL.txt)

## Retained upstream research material

**FFmpeg.** Read the file header and any adjacent `NOTICE` for each provider in your build. For example, the AES implementation carries `LGPL-2.1-or-later` and the H.264 DCT scoring function from FFmpeg’s `CONFIG_GPL` section carries `GPL-2.0-or-later`. The integration guide explains the license selection for the G.711 build. [AES notice](https://github.com/vive-code-lang/ffmpeg/blob/main/ports/ffmpeg/avutil/aes/NOTICE) · [DCT source](https://github.com/vive-code-lang/ffmpeg/blob/main/ports/ffmpeg/me_cmp/encoder_gpl.vive) · [G.711 integration](https://github.com/vive-code-lang/ffmpeg/blob/main/ports/ffmpeg/upstream/README.md)

**DefraDB.** The Rust query substitution patch retains source from `sourcenetwork/defradb.rs` at `76e33a06a85d4e5108a59f2aac92070df70e51de`. The workspace manifest and README declare `Apache-2.0 OR MIT`, and the query crate inherits the workspace license. Vive retains three license documents from the same revision. Confirm which terms cover the files you plan to reuse because their scope is unresolved in the retained records. [Query patch](../core/bench/defradb-ordering/integration/query-substitution.patch) · [Provenance](third-party/defradb-rust-76e33a06/provenance.json)

- [Apache License 2.0 with D2 Foundation attribution](third-party/defradb-rust-76e33a06/APL.txt)
- [Business Source License 1.1 with its original parameters](third-party/defradb-rust-76e33a06/BSL.txt)
- [DefraDB Community License Agreement](third-party/defradb-rust-76e33a06/DCL.txt)

## Authoritative texts

- [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0)
- [LLVM exception](https://spdx.org/licenses/LLVM-exception.html)
