# AV1 S9 sequence selection and S8/S9 MP4 remux

The R47 source at `e75a8f20bc341e3634d3ceeb65c268d618aff8eb` integrated the S9 reader and writer from `8212b59e6d94b13f2c26df7c90dca5594078bee5`. The preceding integrated S8 source is `9f7cc9fc721469a6d31c8a0b16993dfa08c66d5d`. Both port trees match the shared historical `8ea18a74` Core issuer on its compiler modules and runtime. The original program exercised ordinary and DVD-enabled FFmpeg builds. Its recorded clocks used the ordinary profile.

`ffmpeg-port-av1-s9-sequence` times the real `ff_isom_parse_av1_sequence_header` on six original, five mixed, four fixed and four malformed inputs. Each group performs 32,768 traversals. The stock, external and local S9 products separately report the return code and all thirteen fields on every input. The original official-source real group measured 47.42, 41.93 and 35.48 ns per call. The fresh smaller Clang 18 SDK measured 43.87, 38.67 and 32.95 ns.

`ffmpeg-port-av1-s8-s9-remux` times FFmpeg startup through writing a complete MP4 file from each of the three original IVF streams. Its four arms select external or local providers at S8 and S9. Across the two source origins, every stock and checked preparation output matched the original MP4 byte stream, including the 29,567-byte film-grain output, 22,899-byte decode-model output and 1,903-byte R210 output. The source-generation and file-qualification steps are outside the process clock.

`operands.json` retains the original 19 OBU inputs, groups and MP4 output observations. The two FATE movies are retrieved from the pinned public mirror. The short authored R210 fixture is shared with the AV1 format studies. Both original numerical reports and fresh per-invocation reports are retained separately. [Build and run](../README.md)
