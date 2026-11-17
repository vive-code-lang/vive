# URL contexts and unbuffered I/O

FFmpeg resolves an input name to a registered protocol and uses its URLContext
for unbuffered reads, writes, seeks and directory operations. Surface chooses
the protocol, parses inline subfile options, applies the inherited allow/deny
lists, owns resource lifetimes, and retries short or interrupted operations.
The FFmpeg bridge supplies its actual URLProtocol callbacks, AVOption stores,
allocations, clock, interrupt callback and ABI fields.

The buffered client adopts an open transport only after it has allocated its
buffer, constructed the AVIOContext and copied the lists. A failed adoption
leaves the transport with its caller. Accepted clients are released on
adoption failure. The lower-level retry procedure preserves datagram
semantics, including valid zero-length frames and nonblocking reads.

Run `python3 check.py BUILD` with matching `BUILD/{stock,vive}` FFmpeg
configurations and the checked library under `BUILD/link`. The observer
compares callback order, propagated options, partial progress, interruption,
timeout, EOF and seek restoration. FFmpeg copies a real input, and FFprobe
compares its packet records. The client observer exercises flush and close
failures, file handles, directory traversal, accept and handshakes.
