# Android MediaCodec

The `mediacodec-format` package maps FFmpeg profiles and video geometry to Android, writes the encoder and decoder `MediaFormat` fields and assembles encoder packets. Both JNI and the NDK call these checked procedures. Android keeps ownership of the codec, Java objects, native windows and device buffers.

Android’s VP9 encoder supplies WebM `CodecPrivate` separately from coded frames. The packet writer places those bytes in `AV_PKT_DATA_NEW_EXTRADATA` so the first packet starts with its VP9 uncompressed header. AVC/HEVC bytestream prefixes and AV1 configuration OBUs retain their original placement. During decoder drain, format changes and empty buffers advance the platform queue. An SDK timeout or fatal dequeue error is reported once so the caller can finish or flush. [WebM VP9 CodecPrivate](https://www.webmproject.org/docs/container/#vp9-codec-feature-metadata-codecprivate) · [Android VP9 CodecPrivate writer](https://android.googlesource.com/platform/frameworks/av/+/39bd2319b5f51ac3fa15329a082bf1f4be225d57%5E%21/)

The native check accepts an Android stock binary, a checked binary and VP9 IVF/WebM samples. Both binaries need registered `vp9_mediacodec` encode/decode, software `vp9`, `rawvideo` and `framemd5`.

```sh
python3 ports/ffmpeg/mediacodec/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg" "$SAMPLES"/*.webm "$SAMPLES"/*.ivf --adb "$SDK/platform-tools/adb" --serial "$DEVICE"
python3 ports/ffmpeg/mediacodec/check_java.py "$STOCK" "$CHECKED" "$SAMPLES/vp90-2-02-size-66x34.webm" --sdk "$SDK" --ndk "$NDK" --jdk "$JDK" --serial "$DEVICE"
```

The Java fixture runs both MediaCodec interfaces in an Android application. It compares encoded packet timestamps, compressed payloads, codec-configuration metadata and decoded pixels. The standalone check also exercises synchronous and callback-based encoding.

On the Android 35 arm64 AOSP image, the software components `c2.android.vp9.encoder` and `c2.android.vp9.decoder` round-tripped the six-frame input. The 226 upstream vectors produced 2,027 matching frame records across 225 inputs. The component refused one midstream resize to 282×173 in both builds. Its CPU-readable output was 8-bit YUV420 for the tested 10/12-bit and 4:2:2/4:4:4 sources. A six-frame 96×64 WebM with varying alpha produced the same YUV planes as its opaque IVF counterpart. The libvpx decoder preserved the alpha plane.
