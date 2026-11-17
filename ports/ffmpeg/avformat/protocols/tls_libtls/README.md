# libtls backend

Surface configures client and server contexts, chooses the certificate verification and credential options, and translates libtls and FFmpeg callback status codes. The adapter calls libtls and binds the existing nested TCP URL.

`python3 ports/ffmpeg/avformat/protocols/tls_libtls/check.py BUILD` exercises the registered backend against an independent TLS peer. It checks encrypted reads and writes, trust and hostname failures, invalid certificate files, a trusted server and byte-exact FFmpeg CLI input. `tls/check.py` in the parent protocol directory covers shared transport and certificate text.
