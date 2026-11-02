# Source and licenses

The original Vive application, adapters, measurement clients and compiler changes use Apache 2.0 with the LLVM exception. `reader/` contains the historical Vive Rust callers for the upstream CID crate and the checked C export. `bindgen/` invokes upstream rust-bindgen 0.71.1 on the emitted C header. The locked Rust crates retain their own licenses and notices.

The AV1 clients call FFmpeg 8.1.1 APIs. The FFmpeg patch and header are loaded from the pinned Vive port, preserving the upstream FFmpeg patch context. FFmpeg, libdvdread and libdvdnav retain their upstream licenses. The measured DVD-enabled FFmpeg configuration reports GPL version 2 or later. The five FATE streams are retrieved from their recorded upstream mirror. The shared R210 fixture is the original Vive FFmpeg test stream.
