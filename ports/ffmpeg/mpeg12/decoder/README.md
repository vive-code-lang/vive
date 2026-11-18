# MPEG-1/2 decoder syntax

The [header reader](syntax.vive) reads picture, GOP, sequence display and
coding extensions, field offsets and motion-code defaults. The
[sequence reader](sequence.vive) decodes the quantization matrices in their
transmitted scan order, including the entries written before an error.
FFmpeg's registered decoders publish the fields through the existing
codec, picture and pan-scan structures.

Enable `--enable-libvive-mpeg12-decoder` in the candidate build. The native
decoder trace exercises eight header operations on each of 768 malformed,
truncated or independently generated inputs.

```sh
python3 ports/ffmpeg/mpeg12/driver.py ports/ffmpeg/mpeg12/decoder/check.c "$stock" "$checked"
```

On M5 Max and Xeon Platinum 8573C all 5,994,229 bytes of diagnostics, partial matrix writes, decoder
state and consumed positions matched stock. The registered decoder also
passed the three upstream MPEG-2 frame references and four generated
MPEG-1/2 streams.


The [user-data reader](userdata.vive) recognizes A/53 Part 4, SCTE-20,
DVD and Dish Network captions, DTG active-format descriptors and JP3D stereo
layout. Its native oracle exercises format selection, truncated caption words,
allocation failures and the 6,000-byte accumulation boundary.

```sh
python3 ports/ffmpeg/mpeg12/driver.py ports/ffmpeg/mpeg12/decoder/userdata_check.c "$stock" "$checked"
```


The [packet dispatcher](dispatch.vive) handles start-code order, repeated
fields and reference-picture admission. [Picture setup](parameters.vive)
uses the shared AVUtil rational operations for aspect ratio, rate extension
and frame reconfiguration. The registered native packet oracle compares
frame pixels, motion vectors, diagnostics and decoder state after each
packet. It includes truncated slices and out-of-order picture headers.

```sh
python3 ports/ffmpeg/mpeg12/decoder/packet_check.py "$stock" "$checked"
```

Both M5 Max and Xeon Platinum 8573C matched 152 histories, including 731
output pictures, 6,545 exported motion vectors and 140 packet errors, in
the external archive and co-compiled configurations.
