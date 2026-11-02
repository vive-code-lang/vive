# Release source inputs

`manifest.json.gz` describes the source files used by the original native C issuers, standalone applications and FFmpeg release builders. Each edition restores named Git files from public commits, applies its readable compressed Git delta and removes files outside that edition. A corrected configuration adds its own small source delta. Run the [source preparer](../prepare.py) with `--stage-only` to inspect any complete edition.

The seven release identifiers name the original measurements. The nine Git inputs in the manifest are publicly reachable from `b883cb505`. Preparing an edition uses those public objects and the adjacent deltas. The five corrections preserve the measured AMR, channelmap, muxer, showinfo and fourth-release source-map changes.

The restored source includes Vive’s `LICENSE` and `NOTICE`, FFmpeg’s three licenses under `ports/ffmpeg/upstream/licenses`, and `ports/ffmpeg/vp8/libwebp-COPYING`. The original upstream FFmpeg archive carries its own notices. Source and patch context retain their applicable terms.

