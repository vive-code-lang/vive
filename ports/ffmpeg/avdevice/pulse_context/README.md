# PulseAudio device discovery

Surface owns the mainloop, context, operation lifetime, and default-device
selection for source/sink lists. Connection polling reads the context's
actual state, so returning a connected context leaves no callback pointing
into the former stack frame.

`check.py --stock STOCK --vive CHECKED` drives an entirely synthetic PulseAudio
server and event loop. It compares source and sink display fields and defaults,
then exercises connection failure, cancellation, missing operations/defaults,
failed event iteration and context cleanup.
