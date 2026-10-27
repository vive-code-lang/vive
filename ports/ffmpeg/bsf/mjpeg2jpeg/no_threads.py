"""Build the thread-disabled FFprobe and libavcodec for concurrent host calls."""
from build import annexb_build, FLAGS, GROUPS, HERE, library

if __name__ == "__main__":
    flags = [*FLAGS, "--disable-pthreads", "--disable-w32threads", "--disable-os2threads"]
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE, flags, library,
                            unit="bsf/mjpeg2jpeg", groups=GROUPS, programs=("ffprobe",))
