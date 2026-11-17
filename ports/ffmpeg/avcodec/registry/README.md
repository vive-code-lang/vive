# Codec and profile registry

The Surface catalog defines FFmpeg's codec IDs, media types, properties, names, MIME types and profile associations. `profiles.vive` supplies the exported AVProfile arrays. The native projection binds FFmpeg enums and retains stable C addresses for the public descriptors.

The lookup module binary-searches IDs and a separate index of names. Public iteration follows FFmpeg’s codec-ID order. An FFmpeg small build omits long names and profiles and retains MIME types.

Register with `--enable-libvive-codec-registry`. Its public client checks pointer identity, every ID gap, case changes and prefixes, MIME ordering, profile lookup and both ends of iteration.
