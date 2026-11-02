"""Compare wait4 measurements of identical commands from Python and a native launcher."""
import os
from tempfile import TemporaryDirectory

from benchmarks.process_memory import RssLauncher, rss_bytes


def measure_footprints(measure, commands, qualified, cc):
    with TemporaryDirectory(prefix="vive-declaration-rss-") as scratch:
        launcher = RssLauncher(scratch, cc)

        def peak(command, expected, native):
            argv = launcher.command(command) if native else command
            status, stdout, stderr, usage = measure(argv)
            if status or stderr or stdout != expected:
                raise RuntimeError(f"RSS control returned different output for {command}: {stderr}")
            return launcher.peak_bytes() if native else rss_bytes(usage.ru_maxrss)

        native_peaks = {
            fixture: {
                arm: peak(command, qualified[fixture][arm.rsplit("-", 1)[1]], True)
                for arm, command in arms.items()
            }
            for fixture, arms in commands.items()
        }
        cursor = commands["cursor"]
        probes = {
            "empty": (["true"], ""),
            "public": (cursor["candidate-public"], qualified["cursor"]["public"]),
            "snapshot": (cursor["compiled-snapshot"], qualified["cursor"]["snapshot"]),
        }

        def hold_memory(size):
            held = bytearray(size)
            for page in range(0, size, os.sysconf("SC_PAGE_SIZE")):
                held[page] = 1
            rows = {}
            for name, (command, expected) in probes.items():
                rows[name] = {
                    "python_launcher_peak_rss_bytes": peak(command, expected, False),
                    "native_launcher_peak_rss_bytes": peak(command, expected, True),
                }
            return {"held_bytes": len(held), "commands": rows}

        trials = [hold_memory(mib * 1024 * 1024) for mib in (0, 32, 64)]
        return {"native_client_peak_rss_bytes": native_peaks, "launcher_trials": trials}
