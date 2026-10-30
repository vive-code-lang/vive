# AMR formats

`format.vive` owns AMR magic detection, narrowband and wideband raw frame scoring, stream header interpretation, rewind distance and mux headers. The adapter applies these results to FFmpeg streams and uses FFmpeg’s existing AVIO, packet reader and packet writer. The three demuxers (`amr`, `amrnb`, `amrwb`) and the `amr` muxer keep their upstream registrations.

Build the stock and Vive FFmpeg programs from the same upstream source archive. The package enables `--enable-libvive-amr` only in the Vive build. The Clang compiler and the built Vive `nativeC` must be available.

```sh
python ports/ffmpeg/amr/build.py stock --cc clang --archive "$ffmpeg_archive" --out "$build_dir"
python ports/ffmpeg/amr/build.py vive --cc clang --archive "$ffmpeg_archive" --out "$build_dir"
python ports/ffmpeg/amr/check.py --stock "$build_dir/stock" --selected "$build_dir/vive" --out "$results"
```

The comparison runs both actual programs on narrowband and wideband files, raw frames, multichannel streams, short headers and copy remuxes. It retains every command’s exit status, standard output and diagnostics. FFmpeg’s process-local log addresses are normalized for comparison.
