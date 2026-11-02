"""Observe a child process from a native launcher with a small resident footprint."""
from pathlib import Path
import subprocess
import sys


def rss_bytes(value):
    return value if sys.platform == "darwin" else value * 1024


class RssLauncher:
    def __init__(self, directory, compiler="cc"):
        self.executable = Path(directory) / "rss-launcher"
        self.report = Path(directory) / "rss.txt"
        source = Path(__file__).with_name("native") / "rss_launcher.c"
        subprocess.run([compiler, "-O2", source, "-o", self.executable], check=True)

    def command(self, argv):
        return [self.executable, self.report, *argv]

    def peak_bytes(self):
        return rss_bytes(int(self.report.read_text()))
