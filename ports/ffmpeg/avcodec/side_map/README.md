# Packet and frame side-data conversion

The Surface module maps the eleven shared side-data kinds, fills a new owner, and hands it to the destination array. A packet gets its required zero padding. A frame receives an AVBufferRef. Copying before replacing the old entry allows source bytes to borrow from that entry, including a slice of its buffer. A failed buffer allocation leaves the destination intact.

Register with `--enable-libvive-codec-side-map`. The public `check.c` compares both directions, repeated entries, all frame flags and the bytes exposed to callers. Its `packet-alias`, `frame-alias`, `null-payload` and `refused` modes exercise source lifetimes and failure effects independently.
