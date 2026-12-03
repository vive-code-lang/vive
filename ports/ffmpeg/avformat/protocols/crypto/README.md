# AES-CBC URL protocol

Surface owns selection of directional or default keys and IVs, streaming writes, block retention on reads, PKCS#7 padding, seeks and cleanup. The public `av_aes_*` implementation performs the block operation. The adapter maps FFmpeg's `URLContext`, native allocation and nested URL calls.

Reads withhold a ciphertext block until EOF reveals its padding. A seek restarts CBC one block before the requested byte, then consumes enough plaintext to restore the read cursor. FFmpeg's END operation measures a distance back from the encrypted size. The port preserves the pinned decoder's treatment of partial trailing ciphertext and noncanonical padding.

There is one deliberate memory-safety difference. With an explicit, valid decryption IV and a longer default IV, FFmpeg 8.1.1 can copy more than 16 bytes into its active IV when seeking to the first block. The Surface copy uses the common extent of the two views. A candidate-only case verifies the resulting plaintext independently without invoking the original overflowing copy.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-crypto` in the candidate for [`libavformat/crypto.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/crypto/check.py "$OUT"` checks 32 stock-versus-Surface callback histories, including multiple buffer refills, seek/reset, direction-specific options and short or malformed end blocks. It also checks real `ffmpeg` encryption and decryption against OpenSSL AES-CBC ciphertext. OpenSSL is used by the test, and the protocol itself calls FFmpeg's public AES library.
