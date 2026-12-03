# Pro-MPEG forward error correction

The `prompeg` protocol sends repair packets for fixed-size MPEG-TS-over-RTP datagrams. Rows protect consecutive packets. Columns protect packets one row apart. The receiving RTP port determines the two UDP destinations. Column repair goes to the base port plus two and row repair to the base port plus four.

[matrix.vive](matrix.vive) accumulates the recovery header and payload for each row and column. A single allocation holds the row, two column banks and one output packet. One bank supplies the previous matrix's repairs while the other accumulates the current matrix. The pending row is sent as the next row begins. [transport.vive](transport.vive) handles the port range, matrix dimensions, UDP options, and cleanup. The native adapter supplies sockets, allocation, entropy and FFmpeg's URL interface.

The public `l` and `d` AVOptions now have the integer storage their descriptors declare. In stock 8.1.1, setting `d=6` followed by `l=4` leaves the reported row count at zero. Either order configures a 4-by-6 matrix in this provider.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-prompeg` in the candidate for [`libavformat/prompeg.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/prompeg/check.py "$OUT"` against stock and checked FFmpeg build directories. The tests independently reconstruct each repair packet and check every wire byte, including timestamp and length recovery, media sequence wrap, and the first two matrix rotations. They also exercise invalid options, packet-size changes, and the 16-bit media-payload boundary. The [RTP/SRTP checker](../rtp/check.py) tests forwarding through the parent RTP protocol.
