# Local and nested URL protocols

For `concat:file:a|file:b`, FFmpeg first selects the `concat` protocol and then selects the `file` protocol for each child. The checked concatenation worker opens each child, keeps its size, and advances across children on a read. Each file worker holds a native descriptor. The buffered AVIO layer above the URL can combine several reads into one response to a demuxer. Choose a test at the layer where the difference first appears.

## Compare local URLs

From the Vive root, complete the [source and compiler setup](../../upstream/README.md#prepare-the-source-and-compiler). Keep `ARCHIVE` set to the pinned codeload archive. The following builds the local protocols and the data demuxer and muxer in a fresh directory. The checker generates its own inputs.

```sh
urls=ports/ffmpeg/avformat/protocols
pair=$(mktemp -d)
python3 "$urls/build.py" stock --out "$pair" --archive "$ARCHIVE"
python3 "$urls/build.py" vive --out "$pair" --archive "$ARCHIVE"
python3 "$urls/check.py" "$pair"
```

The [checker](check.py) calls registered protocol callbacks directly to compare short reads, seeks, EOF and errors. It also sends `data:application/octet-stream;base64,AAEC/yA=` through stream copy to a pipe. Both commands must emit the bytes `00 01 02 ff 20`. On success the checker prints the number of matching callback histories and confirms that both binaries copied the expected payload.

| Scheme | Checked behavior |
| --- | --- |
| `file`, `pipe`, `fd` | [Descriptor selection, block size, EOF and seek](file.vive) and [filesystem operations](filesystem.vive). The host supplies descriptors, permissions and system calls. |
| `data` | [MIME and option parsing](data.vive) and a borrowed URI or owned decoded buffer. The parser accepts the abbreviated base64 flag `;B` and calls FFmpeg’s `av_base64_decode`. With the pinned allocation rule, `MTI` delivers one byte and `MTI=` delivers two. |
| `subfile` | [Bounded reads and relative seeks](subfile.vive), including the pinned signed C `int` clipping before adding a 64-bit base. |
| `concat`, `concatf` | [File-list parsing, child lifetime and offsets](concat.vive). A quoted `concatf` filename can contain a newline or an escaped trailing space. |

## Find a protocol or transport

For the other providers, [choose a paired build](../../libraries.md#choose-the-build) with the required scheme and backend enabled. `OUT` is the common directory containing `stock/`, `vive/` and `link/`. [List the configured protocols](registry/README.md) to see what each executable can read and write. Follow the component guide for additional SDKs, services or test binaries.

| Task | Component guides |
| --- | --- |
| Parse a URL and establish a stream | [URI syntax](uri/README.md), [query options](udp/query/README.md), [URL contexts](url_context/README.md) and [buffered AVIO](aviobuf/README.md). |
| Transform or fan out bytes | [Asynchronous reads](async_url/README.md), [cache](cache/README.md), [encryption](crypto/README.md), [tee and MD5](output/README.md). |
| Open sockets | [Connection attempts and timeouts](network/support/README.md), [TCP, Unix and Gopher](network/README.md), [UDP](udp/README.md), [SCTP](sctp/README.md). |
| Transfer files or use a gateway | [HTTP, HTTPS and CONNECT](http/README.md), [FTP](ftp/README.md), [SFTP](sftp/README.md), [SMB](smb/README.md), [IPFS and IPNS](gateway/README.md), [Blu-ray](bluray/README.md), [Android content](android/README.md). |
| Connect over TLS or DTLS | [Shared transport](tls/README.md), then the configured backend for [Apple](tls_apple/README.md), [GnuTLS](tls_gnutls/README.md), [libtls](tls_libtls/README.md), [Mbed TLS](tls_mbedtls/README.md), [OpenSSL](tls_openssl/README.md) or [Schannel](tls_schannel/README.md). |
| Stream media in real time | [RTP and SRTP](rtp/README.md), [Pro-MPEG repair packets](prompeg/README.md), [RIST](rist/README.md), [SRT](srt/README.md), [Icecast](icecast/README.md), [MMS](mms/README.md). |
| Exchange RTMP messages | [FFmpeg RTMP sessions](rtmp/README.md), [packets](rtmp/packets/README.md), [encryption](rtmp/encryption/README.md) or the [external librtmp adapter](librtmp/README.md). |
| Publish or receive messages | [AMQP](amqp/README.md) and [ZeroMQ](zmq/README.md). |
