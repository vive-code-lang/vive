"""Exercise the public image command through its file and pipe transports."""
import subprocess


class Cli:
    def __init__(self, binary, work, sanitized=None):
        self.sanitized = Cli(sanitized,work) if sanitized else None
        self.binary = binary
        self.input = work/"cli-input.jpg"
        self.output = work/"cli-output.raw"

    def frames(self, packet, target, expected, valid=True):
        self.input.write_bytes(packet)
        self.output.unlink(missing_ok=True)
        forced = subprocess.run([self.binary, "-v", "error", "-f", "image2", "-c:v", "mjpeg",
            "-i", self.input, "-pix_fmt", target, "-f", "rawvideo", self.output],
            capture_output=True, timeout=30)
        auto = subprocess.run([self.binary, "-v", "error", "-f", "image2pipe", "-i", "pipe:0",
            "-pix_fmt", target, "-f", "rawvideo", "pipe:1"], input=packet,
            capture_output=True, timeout=30)
        for run in (forced,auto):
            assert all(mark not in run.stderr for mark in (b"AddressSanitizer",b"UndefinedBehaviorSanitizer",b"runtime error:")), run.stderr
        if valid:
            assert forced.returncode == auto.returncode == 0, (forced.stderr, auto.stderr)
            assert self.output.read_bytes() == auto.stdout == expected
        else:
            assert forced.returncode and auto.returncode and not self.output.exists() and not auto.stdout
        receipt = {"forced_file_exit": forced.returncode, "auto_pipe_exit": auto.returncode}
        if self.sanitized:
            receipt["asan_ubsan"] = self.sanitized.frames(packet,target,expected,valid)
        return receipt

    def refusals(self, jpeg):
        pgm = b"P5\n1 1\n255\n#"
        cases = [("jpeg-forced-png", jpeg, "png", "gray"),
                 ("pgm-forced-mjpeg", pgm, "mjpeg", "gray"),
                 ("jpeg-to-rgb24", jpeg, "mjpeg", "rgb24"),
                 ("missing-eoi", jpeg[:-2], "mjpeg", "gray")]
        rows = {}
        for name, data, forced, pixel in cases:
            result = subprocess.run([self.binary, "-v", "error", "-f", "image2pipe", "-c:v", forced,
                "-i", "-", "-pix_fmt", pixel, "-f", "rawvideo", "-"], input=data, capture_output=True)
            assert all(mark not in result.stderr for mark in (b"AddressSanitizer",b"UndefinedBehaviorSanitizer",b"runtime error:")), result.stderr
            assert result.returncode and not result.stdout, name
            rows[name] = result.returncode
        if self.sanitized:
            rows["asan_ubsan"] = self.sanitized.refusals(jpeg)
        return rows
