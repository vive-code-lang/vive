# Recovering a Core implementation as Surface

`frames.py` translates typed Core procedures into logical Surface. It keeps their argument order, success and failure outputs, byte layouts and control flow. It writes a module after the Lean frontend has admitted both versions and produced matching declaration headers and checked SSA for every linked procedure.

Run the tool from the repository root. A single input writes to stdout. With multiple inputs, `--out` preserves their layout relative to their common directory. Pass related files together to check their callers with all replacements active.

```sh
(cd core && lake build vive)
python3 ports/ffmpeg/authoring/core_frames/frames.py \
  --revision a8a2e0dd3a --out /tmp/vive-lossless \
  ports/ffmpeg/alac/decoder/cookie.vive ports/ffmpeg/aac/tns/fixed.vive
```

`--revision` reads the selected modules and their imports from Git. It prepares them in scratch and applies the documented removal of the old `import storage` directive. The original source and its notices stay in Git. To transcribe files already in an assembled project, omit `--revision`. Use `--lake /path/to/lake` to select the Core toolchain. [Storage directive migration](https://github.com/vive-code-lang/vive/commit/06aa83041)

The transcriber preserves explicit branches and uses `edit` where a dependency's write effects are unknown. Refine those interfaces and control structures in the maintained module. Qualify its actual FFmpeg callbacks against the pinned stock implementation. [FFmpeg build and comparison](../../upstream/media.md)
