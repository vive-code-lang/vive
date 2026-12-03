# Android content URLs

The `content:` URL asks Android's `ContentResolver` for a
`ParcelFileDescriptor`, detaches its descriptor and hands it to the file reader.
Surface selects read, write or read/write mode, checks JNI results and releases
local references on each exit. The Android adapter supplies the actual JNI and
descriptor calls.

The fixture runs in an Android application process. Its real `ContentProvider`
serves ordinary files and a pipe, records the requested modes, and returns
missing and unavailable results. It also runs both native FFmpeg CLI directions
against the provider and compares the complete output with the input.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Run `python3 ports/ffmpeg/avformat/protocols/android/check.py "$OUT" --sdk SDK --ndk NDK --jdk JDK --serial DEVICE` with
arm64 Android stock and checked FFmpeg builds in `$OUT/stock` and
`$OUT/vive`. The checked build enables the local URL provider and
`--enable-libvive-url-android`. The test builds, installs and removes its
instrumentation APK on the specified device. Android 35, NDK r27c and an
Apple Silicon hardware-accelerated Android emulator were used for the port.
