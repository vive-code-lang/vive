# OpenAL capture

Surface selects the PCM representation, lists names, opens or closes the
endpoint, waits for samples and manages packet allocation. Its packet reader
rejects sample counts whose byte size exceeds FFmpeg's packet ABI.

`check.py --stock STOCK --vive CHECKED` uses virtual ALC entry points for
discovery and capture. It compares mono/stereo 8/16-bit PCM, empty blocking
and nonblocking queues, FFmpeg error codes, and packet disposal. The test
also checks a failed capture start and an invalid format.
