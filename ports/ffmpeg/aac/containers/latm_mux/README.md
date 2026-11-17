# LATM and LOAS muxing

FFmpeg’s registered `latm` muxer writes AAC and ALS access units into LOAS
packets. [mux.vive](mux.vive) admits codec configuration, writes the
AudioMuxElement, and retains the first packet-supplied AudioSpecificConfig
when the stream has no extradata. The `smc-interval` option controls how
often the writer repeats that configuration. The AAC PCE copier aligns its
input and output separately. The muxer clears the byte-alignment bit of an
AAC data-stream element when it moves the payload to an unaligned position.

The adapter binds the existing FFmpeg codec and packet objects, retains
extradata with FFmpeg’s allocator, and submits the header and payload through
AVIO. Framed LATM streams keep the registered raw-packet writer. ADTS packets
use FFmpeg’s `aac_adtstoasc` bitstream filter. [Callback bindings](latm_mux_adapter.h)

FFmpeg 8.1.1’s unconfigured AAC path checked twelve sync bits in an eleven-bit
LOAS syncword. That rejected valid payload lengths from 4,096 through 8,191.
It also checked the previously cached object type when validating a new ALS
configuration. The [native corrections](native-config.patch) cover both
cases in the native control used for comparison. The original ALS writer
also started copying at the ALS-specific header, dropping the MPEG-4 audio
object type and sample rate, and treated a matching ALS payload byte as an
AAC data-stream element. The [ALS correction](native-als-config.patch)
retains the complete AudioSpecificConfig and treats ALS access units as opaque.

The integrated FFmpeg build installs this provider through
`--enable-version3 --enable-libvive-latm-mux`. For the three-way checks,
build the original pinned FFmpeg, a native build with both native patches,
and the Surface build with the native and provider patches. Enable AAC, AAC-LATM and ALS
decoders, the MOV, AAC, LOAS and MPEG-TS demuxers, the ADTS, LATM, MP4, CRC
and PCM S16LE muxers, and rawvideo and PCM S16LE encoders for the FATE recipes.

```sh
python3 ports/ffmpeg/aac/containers/latm_mux/check.py "$stock" "$native" "$surface"
python3 ports/ffmpeg/aac/containers/latm_mux/media.py "$stock" "$native" "$surface" "$samples"
```

The [public API checks](check.py) exercise configuration replacement after a
refused allocation, direct and buffered writes, I/O failures, payload-length
boundaries and a complete 65,535-packet configuration interval. The [media
checks](media.py) compare compressed bytes and decoded AAC PCM from MP4, ADTS
and MPEG-TS inputs, repacketize four original ALS frames, and run the upstream
FATE references. The ALS check reads the configuration and access units back from the wire,
opens the stock ALS decoder from those bytes, and compares its PCM with the
original recording. FFmpeg’s AAC-LATM decoder accepts AAC. Selecting an ALS
decoder from an incoming LOAS stream remains separate from writing the stream.
