# Argonaut CVG packet checksum

The retained `cvg_count` body comes from `3a9ebd4dd61b34becc13e91d737f45e6acad5d0e:ports/ffmpeg/argo_cvg/output.vive`. The original FFmpeg writer calls it before emitting ADPCM packet bytes. The native cases exercise the original 16- and 65,536-byte patterns and the 65,536-byte all-ones packet after 257 writes. Independent Clang++ and Rust controls check the same input span and full-word output admissions, compute the successful 32-bit checksum and preserve the incoming sum on size overflow.

The product study `ffmpeg-port-argo-cvg-packets` counts the complete registered write and read operations. It also compares emitted bytes, retained packets and callback observations. The native cases time only the exported checksum calculation. [Product source and raw measurements](../../../../../studies/ffmpeg/reservation_products/formats/argo-cvg-packets)
